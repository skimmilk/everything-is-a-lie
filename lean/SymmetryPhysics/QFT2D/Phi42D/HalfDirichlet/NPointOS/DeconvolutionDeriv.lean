/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.PolytubeLaplace

/-!
# Multivariate Lightcone Partial Derivatives and Leibniz Calculus on `LCIdx k → ℝ`

Provides the coordinate partial derivative operator `osCoordDeriv`, iterated mixed partial
derivatives `lcMultiDeriv α` and diagonal derivative `lcDiagDeriv d` on `LCIdx k → ℝ`, together
with `ContDiffOn ℝ (⊤ : ℕ∞)` (`C^∞` on open sets) stability, the exact multivariate Leibniz
product rule, the exponential eigenfunction identity `lcDiagDeriv_exp`, and composition with
`∑ ι, u ι`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open Filter Complex

noncomputable section

/-! ### 1. Coordinate Partial Derivatives `osCoordDeriv` and `osCoordDerivIter` -/

/-- Coordinate partial derivative `∂_{u_κ} f(u) = (Df(u))(e_κ)` on `(ι → ℝ) → ℂ`. -/
def osCoordDeriv {ι : Type*} [DecidableEq ι] (κ : ι) (f : (ι → ℝ) → ℂ) (u : ι → ℝ) : ℂ :=
  fderiv ℝ f u (Pi.single κ (1 : ℝ))

/-- `n`-fold iterated coordinate partial derivative `∂_{u_κ}^n f`. -/
def osCoordDerivIter {ι : Type*} [DecidableEq ι] (κ : ι) (n : ℕ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  (osCoordDeriv κ)^[n] f

lemma osCoordDerivIter_zero_order {ι : Type*} [DecidableEq ι] (κ : ι) (f : (ι → ℝ) → ℂ) :
    osCoordDerivIter κ 0 f = f := rfl

lemma osCoordDerivIter_succ {ι : Type*} [DecidableEq ι] (κ : ι) (n : ℕ) (f : (ι → ℝ) → ℂ) :
    osCoordDerivIter κ (n + 1) f = osCoordDeriv κ (osCoordDerivIter κ n f) :=
  Function.iterate_succ_apply' _ n f

lemma osCoordDeriv_contDiffOn {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    {s : Set (ι → ℝ)} (hs : IsOpen s) {f : (ι → ℝ) → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (osCoordDeriv κ f) s :=
  (hf.fderiv_of_isOpen hs (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const

lemma osCoordDerivIter_contDiffOn {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    {s : Set (ι → ℝ)} (hs : IsOpen s) :
    ∀ (n : ℕ) {f : (ι → ℝ) → ℂ},
      ContDiffOn ℝ (⊤ : ℕ∞) f s → ContDiffOn ℝ (⊤ : ℕ∞) (osCoordDerivIter κ n f) s
  | 0, _, hf => hf
  | n + 1, _, hf => by
    rw [osCoordDerivIter_succ]
    exact osCoordDeriv_contDiffOn κ hs (osCoordDerivIter_contDiffOn κ hs n hf)

lemma osCoordDeriv_congr_of_eventuallyEq {ι : Type*} [DecidableEq ι] (κ : ι)
    {f g : (ι → ℝ) → ℂ} {u : ι → ℝ} (h : f =ᶠ[𝓝 u] g) :
    osCoordDeriv κ f u = osCoordDeriv κ g u := by
  unfold osCoordDeriv; rw [h.fderiv_eq]

lemma osCoordDerivIter_congr_of_eventuallyEq {ι : Type*} [DecidableEq ι] (κ : ι) :
    ∀ (n : ℕ) {f g : (ι → ℝ) → ℂ} {u : ι → ℝ}, f =ᶠ[𝓝 u] g →
      osCoordDerivIter κ n f u = osCoordDerivIter κ n g u
  | 0, _, _, _, h => h.eq_of_nhds
  | n + 1, _, _, _, h => by
    rw [osCoordDerivIter_succ, osCoordDerivIter_succ]
    refine osCoordDeriv_congr_of_eventuallyEq κ ?_
    filter_upwards [h.eventually_nhds] with v hv
    exact osCoordDerivIter_congr_of_eventuallyEq κ n hv

lemma osCoordDeriv_const {ι : Type*} [DecidableEq ι] (κ : ι) (c : ℂ) (u : ι → ℝ) :
    osCoordDeriv κ (fun _ => c) u = 0 := by simp [osCoordDeriv]

lemma osCoordDeriv_zero {ι : Type*} [DecidableEq ι] (κ : ι) :
    osCoordDeriv κ (0 : (ι → ℝ) → ℂ) = 0 := funext (osCoordDeriv_const κ 0)

lemma osCoordDerivIter_zero {ι : Type*} [DecidableEq ι] (κ : ι) :
    ∀ n : ℕ, osCoordDerivIter κ n (0 : (ι → ℝ) → ℂ) = 0
  | 0 => rfl
  | n + 1 => by rw [osCoordDerivIter_succ, osCoordDerivIter_zero κ n, osCoordDeriv_zero]

lemma osCoordDeriv_add {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    {s : Set (ι → ℝ)} (hs : IsOpen s) {f g : (ι → ℝ) → ℂ} {u : ι → ℝ} (hu : u ∈ s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    osCoordDeriv κ (fun v => f v + g v) u = osCoordDeriv κ f u + osCoordDeriv κ g u := by
  unfold osCoordDeriv
  rw [fderiv_fun_add ((hf.contDiffAt (hs.mem_nhds hu)).differentiableAt (by simp))
    ((hg.contDiffAt (hs.mem_nhds hu)).differentiableAt (by simp))]; rfl

lemma osCoordDeriv_const_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι) (c : ℂ)
    {s : Set (ι → ℝ)} (hs : IsOpen s) {f : (ι → ℝ) → ℂ} {u : ι → ℝ} (hu : u ∈ s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) :
    osCoordDeriv κ (fun v => c * f v) u = c * osCoordDeriv κ f u := by
  unfold osCoordDeriv
  have h1 : fderiv ℝ (fun v => c • f v) u = c • fderiv ℝ f u :=
    fderiv_const_smul ((hf.contDiffAt (hs.mem_nhds hu)).differentiableAt (by simp)) c
  simpa [smul_eq_mul] using congr_arg (fun L : (ι → ℝ) →L[ℝ] ℂ => L (Pi.single κ (1 : ℝ))) h1

lemma osCoordDeriv_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    {s : Set (ι → ℝ)} (hs : IsOpen s) {f g : (ι → ℝ) → ℂ} {u : ι → ℝ} (hu : u ∈ s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    osCoordDeriv κ (fun v => f v * g v) u = osCoordDeriv κ f u * g u + f u * osCoordDeriv κ g u := by
  unfold osCoordDeriv
  rw [fderiv_fun_mul ((hf.contDiffAt (hs.mem_nhds hu)).differentiableAt (by simp))
    ((hg.contDiffAt (hs.mem_nhds hu)).differentiableAt (by simp))]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma osCoordDerivIter_add {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    {s : Set (ι → ℝ)} (hs : IsOpen s) :
    ∀ (n : ℕ) {f g : (ι → ℝ) → ℂ} {u : ι → ℝ}, u ∈ s →
      ContDiffOn ℝ (⊤ : ℕ∞) f s → ContDiffOn ℝ (⊤ : ℕ∞) g s →
      osCoordDerivIter κ n (fun v => f v + g v) u = osCoordDerivIter κ n f u + osCoordDerivIter κ n g u
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, f, g, u, hu, hf, hg => by
    rw [osCoordDerivIter_succ, osCoordDerivIter_succ, osCoordDerivIter_succ]
    have hev : osCoordDerivIter κ n (fun v => f v + g v) =ᶠ[𝓝 u]
        fun v => osCoordDerivIter κ n f v + osCoordDerivIter κ n g v := by
      filter_upwards [hs.mem_nhds hu] with v hv
      exact osCoordDerivIter_add κ hs n hv hf hg
    rw [osCoordDeriv_congr_of_eventuallyEq κ hev]
    exact osCoordDeriv_add κ hs hu (osCoordDerivIter_contDiffOn κ hs n hf) (osCoordDerivIter_contDiffOn κ hs n hg)

lemma osCoordDerivIter_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι) (c : ℂ)
    {s : Set (ι → ℝ)} (hs : IsOpen s) :
    ∀ (n : ℕ) {f : (ι → ℝ) → ℂ} {u : ι → ℝ}, u ∈ s → ContDiffOn ℝ (⊤ : ℕ∞) f s →
      osCoordDerivIter κ n (fun v => c * f v) u = c * osCoordDerivIter κ n f u
  | 0, _, _, _, _ => rfl
  | n + 1, f, u, hu, hf => by
    rw [osCoordDerivIter_succ, osCoordDerivIter_succ]
    have hev : osCoordDerivIter κ n (fun v => c * f v) =ᶠ[𝓝 u] fun v => c * osCoordDerivIter κ n f v := by
      filter_upwards [hs.mem_nhds hu] with v hv
      exact osCoordDerivIter_const_mul κ c hs n hv hf
    rw [osCoordDeriv_congr_of_eventuallyEq κ hev]
    exact osCoordDeriv_const_smul κ c hs hu (osCoordDerivIter_contDiffOn κ hs n hf)

lemma osCoordDerivIter_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (κ : ι) (n : ℕ)
    {s : Set (ι → ℝ)} (hs : IsOpen s) (t : Finset α) (F : α → (ι → ℝ) → ℂ) {u : ι → ℝ} (hu : u ∈ s)
    (hF : ∀ a ∈ t, ContDiffOn ℝ (⊤ : ℕ∞) (F a) s) :
    osCoordDerivIter κ n (fun v => ∑ a ∈ t, F a v) u = ∑ a ∈ t, osCoordDerivIter κ n (F a) u := by
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    change osCoordDerivIter κ n 0 u = 0
    rw [osCoordDerivIter_zero]; rfl
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hFa : ContDiffOn ℝ (⊤ : ℕ∞) (F a) s := hF a (Finset.mem_insert_self a t)
    have hFs : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => ∑ b ∈ t, F b v) s :=
      ContDiffOn.sum fun b hb => hF b (Finset.mem_insert_of_mem hb)
    rw [osCoordDerivIter_add κ hs n hu hFa hFs, ih fun b hb => hF b (Finset.mem_insert_of_mem hb)]

/-- 1D Leibniz product rule for `osCoordDerivIter`. -/
lemma osCoordDerivIter_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    {s : Set (ι → ℝ)} (hs : IsOpen s) :
    ∀ (n : ℕ) {f g : (ι → ℝ) → ℂ} {u : ι → ℝ}, u ∈ s →
      ContDiffOn ℝ (⊤ : ℕ∞) f s → ContDiffOn ℝ (⊤ : ℕ∞) g s →
      osCoordDerivIter κ n (fun v => f v * g v) u =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * osCoordDerivIter κ j f u * osCoordDerivIter κ (n - j) g u
  | 0, _, _, _, _, _, _ => by simp [osCoordDerivIter_zero_order]
  | n + 1, f, g, u, hu, hf, hg => by
    rw [osCoordDerivIter_succ]
    have hev : osCoordDerivIter κ n (fun v => f v * g v) =ᶠ[𝓝 u]
        fun v => ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * osCoordDerivIter κ j f v * osCoordDerivIter κ (n - j) g v := by
      filter_upwards [hs.mem_nhds hu] with v hv
      exact osCoordDerivIter_mul κ hs n hv hf hg
    rw [osCoordDeriv_congr_of_eventuallyEq κ hev]
    have hsum_d := osCoordDerivIter_sum κ 1 hs (Finset.range (n + 1))
      (fun j v => (n.choose j : ℂ) * (osCoordDerivIter κ j f v * osCoordDerivIter κ (n - j) g v)) hu
      (fun j _ => contDiffOn_const.mul ((osCoordDerivIter_contDiffOn κ hs j hf).mul
        (osCoordDerivIter_contDiffOn κ hs (n - j) hg)))
    have hrew : osCoordDeriv κ (fun v => ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * osCoordDerivIter κ j f v * osCoordDerivIter κ (n - j) g v) u =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
          (osCoordDerivIter κ (j + 1) f u * osCoordDerivIter κ (n - j) g u +
           osCoordDerivIter κ j f u * osCoordDerivIter κ (n - j + 1) g u) := by
      have h1 : (fun v => ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * osCoordDerivIter κ j f v * osCoordDerivIter κ (n - j) g v) =
          (fun v => ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (osCoordDerivIter κ j f v * osCoordDerivIter κ (n - j) g v)) := by
        ext v; refine Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      rw [h1]
      change osCoordDerivIter κ 1 _ u = _
      rw [hsum_d]
      refine Finset.sum_congr rfl fun j _ => ?_
      change osCoordDeriv κ (fun v => (n.choose j : ℂ) * (osCoordDerivIter κ j f v * osCoordDerivIter κ (n - j) g v)) u = _
      rw [osCoordDeriv_const_smul κ _ hs hu ((osCoordDerivIter_contDiffOn κ hs j hf).mul
            (osCoordDerivIter_contDiffOn κ hs (n - j) hg)),
        osCoordDeriv_mul κ hs hu (osCoordDerivIter_contDiffOn κ hs j hf) (osCoordDerivIter_contDiffOn κ hs (n - j) hg),
        ← osCoordDerivIter_succ, ← osCoordDerivIter_succ]
    rw [hrew]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j => ((n + 1).choose j : ℂ) * osCoordDerivIter κ j f u * osCoordDerivIter κ (n + 1 - j) g u) (n + 1)]
    have hsplit1 : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (osCoordDerivIter κ (j + 1) f u * osCoordDerivIter κ (n - j) g u)) =
        (∑ j ∈ Finset.range n, (n.choose j : ℂ) * osCoordDerivIter κ (j + 1) f u * osCoordDerivIter κ (n - j) g u) +
        osCoordDerivIter κ (n + 1) f u * osCoordDerivIter κ 0 g u := by
      rw [Finset.sum_range_succ]; simp [mul_assoc]
    have hsplit2 : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (osCoordDerivIter κ j f u * osCoordDerivIter κ (n - j + 1) g u)) =
        osCoordDerivIter κ 0 f u * osCoordDerivIter κ (n + 1) g u +
        ∑ j ∈ Finset.range n, (n.choose (j + 1) : ℂ) * osCoordDerivIter κ (j + 1) f u * osCoordDerivIter κ (n - j) g u := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      have heq : 1 + (n - (j + 1)) = n - j := by omega
      rw [heq, mul_assoc]
    rw [hsplit1, hsplit2, Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self]
    have hmid : (∑ j ∈ Finset.range n, ((n + 1).choose (j + 1) : ℂ) * osCoordDerivIter κ (j + 1) f u * osCoordDerivIter κ (n + 1 - (j + 1)) g u) =
        (∑ j ∈ Finset.range n, (n.choose j : ℂ) * osCoordDerivIter κ (j + 1) f u * osCoordDerivIter κ (n - j) g u) +
        (∑ j ∈ Finset.range n, (n.choose (j + 1) : ℂ) * osCoordDerivIter κ (j + 1) f u * osCoordDerivIter κ (n - j) g u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hmid]; ring

/-! ### 2. Mixed Partial Derivatives `lcMultiDeriv` and `lcDiagDeriv` on `LCIdx k → ℝ` -/

/-- Canonical duplicate-free enumeration of `LCIdx k = Fin k × Bool`. -/
def lcIdxList (k : ℕ) : List (LCIdx k) := (List.finRange k).flatMap fun j => [(j, false), (j, true)]

lemma mem_lcIdxList {k : ℕ} (ι : LCIdx k) : ι ∈ lcIdxList k := by
  rcases ι with ⟨j, b⟩
  simp only [lcIdxList, List.mem_flatMap, List.mem_finRange, true_and]; exact ⟨j, by cases b <;> simp⟩

lemma lcIdxList_nodup (k : ℕ) : (lcIdxList k).Nodup := by
  unfold lcIdxList; rw [List.nodup_flatMap]; refine ⟨fun j _ => by simp, ?_⟩
  refine (List.nodup_finRange k).imp_of_mem fun {a b} _ _ hab x hxa hxb => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
  rcases hxa with rfl | rfl <;> rcases hxb with h | h <;> exact hab (congr_arg Prod.fst h)

/-- Iterated partial derivative along a list of coordinates `L`. -/
def listMultiDeriv {ι : Type*} [DecidableEq ι] (L : List ι) (α : ι → ℕ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  L.foldr (fun κ g => osCoordDerivIter κ (α κ) g) f

lemma listMultiDeriv_nil {ι : Type*} [DecidableEq ι] (α : ι → ℕ) (f : (ι → ℝ) → ℂ) : listMultiDeriv [] α f = f := rfl
lemma listMultiDeriv_cons {ι : Type*} [DecidableEq ι] (κ : ι) (L : List ι) (α : ι → ℕ) (f : (ι → ℝ) → ℂ) :
    listMultiDeriv (κ :: L) α f = osCoordDerivIter κ (α κ) (listMultiDeriv L α f) := rfl

private lemma listMultiDeriv_congr_order {ι : Type*} [DecidableEq ι] :
    ∀ (L : List ι) {γ₁ γ₂ : ι → ℕ} (h : (ι → ℝ) → ℂ),
      (∀ i ∈ L, γ₁ i = γ₂ i) → listMultiDeriv L γ₁ h = listMultiDeriv L γ₂ h
  | [], _, _, _, _ => rfl
  | a :: tl, _, _, h, heq => by
    rw [listMultiDeriv_cons, listMultiDeriv_cons, heq a (List.mem_cons_self ..),
      listMultiDeriv_congr_order tl h fun i hi => heq i (List.mem_cons_of_mem a hi)]

/-- Mixed partial derivative `∏_{ι : LCIdx k} ∂_{u_ι}^{α ι}` on `LCIdx k → ℝ`. -/
def lcMultiDeriv {k : ℕ} (α : LCIdx k → ℕ) (f : (LCIdx k → ℝ) → ℂ) : (LCIdx k → ℝ) → ℂ := listMultiDeriv (lcIdxList k) α f

/-- Diagonal lightcone derivative `∏_{ι : LCIdx k} ∂_{u_ι}^d` on `LCIdx k → ℝ`. -/
def lcDiagDeriv {k : ℕ} (d : ℕ) (f : (LCIdx k → ℝ) → ℂ) : (LCIdx k → ℝ) → ℂ := lcMultiDeriv (fun _ => d) f

lemma listMultiDeriv_contDiffOn {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set (ι → ℝ)} (hs : IsOpen s) :
    ∀ (L : List ι) (α : ι → ℕ) {f : (ι → ℝ) → ℂ},
      ContDiffOn ℝ (⊤ : ℕ∞) f s → ContDiffOn ℝ (⊤ : ℕ∞) (listMultiDeriv L α f) s
  | [], _, _, hf => hf
  | κ :: L, α, _, hf => osCoordDerivIter_contDiffOn κ hs (α κ) (listMultiDeriv_contDiffOn hs L α hf)

lemma lcMultiDeriv_contDiffOn {k : ℕ} (α : LCIdx k → ℕ) {s : Set (LCIdx k → ℝ)} (hs : IsOpen s)
    {f : (LCIdx k → ℝ) → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) : ContDiffOn ℝ (⊤ : ℕ∞) (lcMultiDeriv α f) s :=
  listMultiDeriv_contDiffOn hs (lcIdxList k) α hf

lemma listMultiDeriv_congr_of_eventuallyEq {ι : Type*} [DecidableEq ι] :
    ∀ (L : List ι) (α : ι → ℕ) {f g : (ι → ℝ) → ℂ} {u : ι → ℝ},
      f =ᶠ[𝓝 u] g → listMultiDeriv L α f u = listMultiDeriv L α g u
  | [], _, _, _, _, h => h.eq_of_nhds
  | κ :: L, α, _, _, _, h => osCoordDerivIter_congr_of_eventuallyEq κ (α κ)
      (h.eventually_nhds.mono fun _ hv => listMultiDeriv_congr_of_eventuallyEq L α hv)

lemma lcMultiDeriv_congr_of_eventuallyEq {k : ℕ} (α : LCIdx k → ℕ)
    {f g : (LCIdx k → ℝ) → ℂ} {u : LCIdx k → ℝ} (h : f =ᶠ[𝓝 u] g) : lcMultiDeriv α f u = lcMultiDeriv α g u :=
  listMultiDeriv_congr_of_eventuallyEq (lcIdxList k) α h

lemma listMultiDeriv_zero {ι : Type*} [DecidableEq ι] :
    ∀ (L : List ι) (α : ι → ℕ), listMultiDeriv L α (0 : (ι → ℝ) → ℂ) = 0
  | [], _ => rfl
  | κ :: L, α => by rw [listMultiDeriv_cons, listMultiDeriv_zero L α, osCoordDerivIter_zero]

lemma lcMultiDeriv_zero_order {k : ℕ} (f : (LCIdx k → ℝ) → ℂ) : lcMultiDeriv (0 : LCIdx k → ℕ) f = f := by
  suffices ∀ L : List (LCIdx k), listMultiDeriv L 0 f = f from this (lcIdxList k)
  intro L; induction L with | nil => rfl | cons _ _ ih => rw [listMultiDeriv_cons, ih]; rfl

lemma listMultiDeriv_add {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set (ι → ℝ)} (hs : IsOpen s) :
    ∀ (L : List ι) (α : ι → ℕ) {f g : (ι → ℝ) → ℂ} {u : ι → ℝ}, u ∈ s →
      ContDiffOn ℝ (⊤ : ℕ∞) f s → ContDiffOn ℝ (⊤ : ℕ∞) g s →
      listMultiDeriv L α (fun v => f v + g v) u = listMultiDeriv L α f u + listMultiDeriv L α g u
  | [], _, _, _, _, _, _, _ => rfl
  | κ :: L, α, f, g, u, hu, hf, hg => by
    rw [listMultiDeriv_cons, listMultiDeriv_cons, listMultiDeriv_cons]
    have hev : listMultiDeriv L α (fun v => f v + g v) =ᶠ[𝓝 u]
        fun v => listMultiDeriv L α f v + listMultiDeriv L α g v := by
      filter_upwards [hs.mem_nhds hu] with v hv
      exact listMultiDeriv_add hs L α hv hf hg
    rw [osCoordDerivIter_congr_of_eventuallyEq κ (α κ) hev]
    exact osCoordDerivIter_add κ hs (α κ) hu (listMultiDeriv_contDiffOn hs L α hf)
      (listMultiDeriv_contDiffOn hs L α hg)

lemma listMultiDeriv_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ)
    {s : Set (ι → ℝ)} (hs : IsOpen s) :
    ∀ (L : List ι) (α : ι → ℕ) {f : (ι → ℝ) → ℂ} {u : ι → ℝ}, u ∈ s →
      ContDiffOn ℝ (⊤ : ℕ∞) f s → listMultiDeriv L α (fun v => c * f v) u = c * listMultiDeriv L α f u
  | [], _, _, _, _, _ => rfl
  | κ :: L, α, f, u, hu, hf => by
    rw [listMultiDeriv_cons, listMultiDeriv_cons]
    have hev : listMultiDeriv L α (fun v => c * f v) =ᶠ[𝓝 u] fun v => c * listMultiDeriv L α f v := by
      filter_upwards [hs.mem_nhds hu] with v hv
      exact listMultiDeriv_const_mul c hs L α hv hf
    rw [osCoordDerivIter_congr_of_eventuallyEq κ (α κ) hev]
    exact osCoordDerivIter_const_mul κ c hs (α κ) hu (listMultiDeriv_contDiffOn hs L α hf)

lemma lcMultiDeriv_add {k : ℕ} (α : LCIdx k → ℕ) {s : Set (LCIdx k → ℝ)} (hs : IsOpen s)
    {f g : (LCIdx k → ℝ) → ℂ} {u : LCIdx k → ℝ} (hu : u ∈ s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    lcMultiDeriv α (fun v => f v + g v) u = lcMultiDeriv α f u + lcMultiDeriv α g u :=
  listMultiDeriv_add hs (lcIdxList k) α hu hf hg

lemma lcMultiDeriv_const_mul {k : ℕ} (α : LCIdx k → ℕ) (c : ℂ) {s : Set (LCIdx k → ℝ)} (hs : IsOpen s)
    {f : (LCIdx k → ℝ) → ℂ} {u : LCIdx k → ℝ} (hu : u ∈ s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) :
    lcMultiDeriv α (fun v => c * f v) u = c * lcMultiDeriv α f u :=
  listMultiDeriv_const_mul c hs (lcIdxList k) α hu hf

lemma lcMultiDeriv_sum {k : ℕ} {γ : Type*} (α : LCIdx k → ℕ) {s : Set (LCIdx k → ℝ)} (hs : IsOpen s)
    (t : Finset γ) (F : γ → (LCIdx k → ℝ) → ℂ) {u : LCIdx k → ℝ} (hu : u ∈ s)
    (hF : ∀ a ∈ t, ContDiffOn ℝ (⊤ : ℕ∞) (F a) s) :
    lcMultiDeriv α (fun v => ∑ a ∈ t, F a v) u = ∑ a ∈ t, lcMultiDeriv α (F a) u := by
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    change listMultiDeriv (lcIdxList k) α 0 u = 0
    rw [listMultiDeriv_zero]; rfl
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lcMultiDeriv_add α hs hu (hF a (Finset.mem_insert_self a t))
      (ContDiffOn.sum fun b hb => hF b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hF b (Finset.mem_insert_of_mem hb)]

/-- Multivariate Leibniz product rule along any duplicate-free list `L`. -/
lemma listMultiDeriv_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set (ι → ℝ)} (hs : IsOpen s) :
    ∀ (L : List ι) (_hL : L.Nodup) (α : ι → ℕ) {f g : (ι → ℝ) → ℂ} {u : ι → ℝ}, u ∈ s →
      ContDiffOn ℝ (⊤ : ℕ∞) f s → ContDiffOn ℝ (⊤ : ℕ∞) g s →
      listMultiDeriv L α (fun v => f v * g v) u =
        ∑ β ∈ (Fintype.piFinset fun i : ι => if i ∈ L then Finset.range (α i + 1) else {0}),
          (∏ i ∈ L.toFinset, ((α i).choose (β i) : ℂ)) *
            listMultiDeriv L β f u * listMultiDeriv L (fun i => α i - β i) g u
  | [], _, α, _, _, _, _, _, _ => by
    have hset : (Fintype.piFinset fun i : ι => if i ∈ ([] : List ι) then Finset.range (α i + 1) else {0}) = {0} := by
      ext β; simp [funext_iff]
    rw [hset]; simp [listMultiDeriv_nil]
  | κ :: L, hL, α, f, g, u, hu, hf, hg => by
    rcases List.nodup_cons.mp hL with ⟨hκL, hL_nd⟩
    let S_L : Finset (ι → ℕ) := Fintype.piFinset fun i : ι => if i ∈ L then Finset.range (α i + 1) else {0}
    rw [listMultiDeriv_cons]
    have hev : listMultiDeriv L α (fun v => f v * g v) =ᶠ[𝓝 u]
        fun v => ∑ β ∈ S_L, (∏ i ∈ L.toFinset, ((α i).choose (β i) : ℂ)) *
          (listMultiDeriv L β f v * listMultiDeriv L (fun i => α i - β i) g v) := by
      filter_upwards [hs.mem_nhds hu] with v hv
      simpa only [mul_assoc] using listMultiDeriv_mul hs L hL_nd α hv hf hg
    rw [osCoordDerivIter_congr_of_eventuallyEq κ (α κ) hev]
    rw [osCoordDerivIter_sum κ (α κ) hs S_L _ hu fun β _ =>
      contDiffOn_const.mul ((listMultiDeriv_contDiffOn hs L β hf).mul
        (listMultiDeriv_contDiffOn hs L (fun i => α i - β i) hg))]
    have hstep (β : ι → ℕ) :
        osCoordDerivIter κ (α κ)
            (fun v => (∏ i ∈ L.toFinset, ((α i).choose (β i) : ℂ)) *
              (listMultiDeriv L β f v * listMultiDeriv L (fun i => α i - β i) g v)) u =
          ∑ j ∈ Finset.range (α κ + 1),
            (((α κ).choose j : ℂ) * ∏ i ∈ L.toFinset, ((α i).choose (β i) : ℂ)) *
              osCoordDerivIter κ j (listMultiDeriv L β f) u *
              osCoordDerivIter κ (α κ - j) (listMultiDeriv L (fun i => α i - β i) g) u := by
      rw [osCoordDerivIter_const_mul κ _ hs (α κ) hu ((listMultiDeriv_contDiffOn hs L β hf).mul
        (listMultiDeriv_contDiffOn hs L (fun i => α i - β i) hg)),
        osCoordDerivIter_mul κ hs (α κ) hu (listMultiDeriv_contDiffOn hs L β hf)
          (listMultiDeriv_contDiffOn hs L (fun i => α i - β i) hg),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hstep]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p : (ι → ℕ) × ℕ => Function.update p.1 κ p.2)
      (fun γ : ι → ℕ => (Function.update γ κ 0, γ κ)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨β, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hβ, hj⟩
      rw [Fintype.mem_piFinset] at hβ ⊢
      intro i
      by_cases hi : i = κ
      · subst hi; simp [hj]
      · simp only [Function.update_of_ne hi, List.mem_cons, hi, false_or]
        exact hβ i
    · intro γ hγ
      rw [Fintype.mem_piFinset] at hγ
      rw [Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, by simpa using hγ κ⟩
      by_cases hi : i = κ
      · subst hi; simp [hκL]
      · have hgi := hγ i
        simp only [List.mem_cons, hi, false_or] at hgi
        simpa [Function.update_of_ne hi] using hgi
    · intro ⟨β, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hβ, _⟩
      rw [Fintype.mem_piFinset] at hβ
      have hβκ : β κ = 0 := by simpa [hκL] using hβ κ
      ext i
      · by_cases hi : i = κ
        · subst hi; simp [hβκ]
        · simp [hi]
      · simp
    · intro γ _; ext i; by_cases hi : i = κ <;> simp [hi]
    · intro ⟨β, j⟩ _
      have hprod : (∏ i ∈ (κ :: L).toFinset, ((α i).choose (Function.update β κ j i) : ℂ)) =
          ((α κ).choose j : ℂ) * ∏ i ∈ L.toFinset, ((α i).choose (β i) : ℂ) := by
        rw [List.toFinset_cons, Finset.prod_insert (by simpa using hκL), Function.update_self]
        congr 1; refine Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ κ := fun h => hκL (by simpa [h] using hi)
          rw [Function.update_of_ne hne]
      have hfL : listMultiDeriv L (Function.update β κ j) f = listMultiDeriv L β f :=
        listMultiDeriv_congr_order L f fun i hi =>
          Function.update_of_ne (fun h : i = κ => hκL (h ▸ hi)) _ _
      have hgL : listMultiDeriv L (fun i => α i - Function.update β κ j i) g =
          listMultiDeriv L (fun i => α i - β i) g :=
        listMultiDeriv_congr_order L g fun i hi => by
          rw [Function.update_of_ne (fun h : i = κ => hκL (h ▸ hi))]
      simp only [listMultiDeriv_cons, hprod, Function.update_self, hfL, hgL]

/-- **Multivariate Leibniz Product Rule on `LCIdx k → ℝ`.** -/
theorem lcMultiDeriv_mul {k : ℕ} (α : LCIdx k → ℕ) {s : Set (LCIdx k → ℝ)} (hs : IsOpen s)
    {f g : (LCIdx k → ℝ) → ℂ} {u : LCIdx k → ℝ} (hu : u ∈ s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    lcMultiDeriv α (fun v => f v * g v) u =
      ∑ β ∈ Fintype.piFinset (fun ι : LCIdx k => Finset.range (α ι + 1)),
        (∏ ι : LCIdx k, ((α ι).choose (β ι) : ℂ)) *
          lcMultiDeriv β f u * lcMultiDeriv (fun ι => α ι - β ι) g u := by
  have hraw := listMultiDeriv_mul hs (lcIdxList k) (lcIdxList_nodup k) α hu hf hg
  have htoFin : (lcIdxList k).toFinset = Finset.univ := by ext ι; simp [mem_lcIdxList]
  rw [lcMultiDeriv, hraw, htoFin]
  exact Finset.sum_congr (by ext β; simp [mem_lcIdxList]) fun _ _ => rfl

/-! ### 3. Exponential Eigenfunction and Sum Composition -/

lemma osCoordDeriv_exp_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (κ : ι) (u : ι → ℝ) :
    osCoordDeriv κ (fun v : ι → ℝ => Complex.exp (-∑ i : ι, z i * (v i : ℂ))) u =
      (-z κ) * Complex.exp (-∑ i : ι, z i * (u i : ℂ)) := by
  let L : (ι → ℝ) →L[ℝ] ℂ :=
    -∑ i : ι, (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (z i)).comp
      (ContinuousLinearMap.proj (R := ℝ) i)
  have hL_apply (v : ι → ℝ) : L v = -∑ i : ι, z i * (v i : ℂ) := by
    simp only [L, FunLike.coe_neg, FunLike.coe_sum, Pi.neg_apply, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.real_smul, mul_comm]
  have hhd : HasFDerivAt (fun v : ι → ℝ => Complex.exp (L v))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L u))).restrictScalars ℝ).comp L) u :=
    ((Complex.hasDerivAt_exp (L u)).hasFDerivAt.restrictScalars ℝ).comp u L.hasFDerivAt
  have heq : (fun v : ι → ℝ => Complex.exp (-∑ i : ι, z i * (v i : ℂ))) = fun v => Complex.exp (L v) := by
    ext v; rw [hL_apply]
  unfold osCoordDeriv
  rw [heq, hhd.fderiv]
  change (L (Pi.single κ (1 : ℝ))) * Complex.exp (L u) = _
  rw [hL_apply, hL_apply]
  have hsingle : (∑ i : ι, z i * (((Pi.single κ (1 : ℝ) : ι → ℝ) i : ℝ) : ℂ)) = z κ := by
    rw [Finset.sum_eq_single κ]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ κ) h
  rw [hsingle]

lemma osCoordDerivIter_exp_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (κ : ι) :
    ∀ (n : ℕ) (u : ι → ℝ),
      osCoordDerivIter κ n (fun v : ι → ℝ => Complex.exp (-∑ i : ι, z i * (v i : ℂ))) u =
        (-z κ) ^ n * Complex.exp (-∑ i : ι, z i * (u i : ℂ))
  | 0, u => by simp [osCoordDerivIter_zero_order]
  | n + 1, u => by
    rw [osCoordDerivIter_succ]
    have heq : osCoordDerivIter κ n (fun v : ι → ℝ => Complex.exp (-∑ i : ι, z i * (v i : ℂ))) =
        fun v => (-z κ) ^ n * Complex.exp (-∑ i : ι, z i * (v i : ℂ)) :=
      funext (osCoordDerivIter_exp_linear z κ n)
    rw [heq]
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ι → ℝ => Complex.exp (-∑ i : ι, z i * (v i : ℂ))) Set.univ := by
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun v : ι → ℝ => -∑ i : ι, z i * (v i : ℂ)) :=
        (ContDiff.sum fun i _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).neg
      exact (Complex.contDiff_exp.comp hlin).contDiffOn
    rw [osCoordDeriv_const_smul κ _ isOpen_univ (Set.mem_univ u) hcd, osCoordDeriv_exp_linear, pow_succ]; ring

/-- **Exponential Eigenfunction Identity for `lcMultiDeriv`.** -/
theorem lcMultiDeriv_exp {k : ℕ} (α : LCIdx k → ℕ) (z : LCIdx k → ℂ) (u : LCIdx k → ℝ) :
    lcMultiDeriv α (fun v : LCIdx k → ℝ => Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ))) u =
      (∏ ι : LCIdx k, (-z ι) ^ (α ι)) * Complex.exp (-∑ ι : LCIdx k, z ι * (u ι : ℂ)) := by
  have hlist : ∀ (L : List (LCIdx k)) (_hL : L.Nodup) (v : LCIdx k → ℝ),
      listMultiDeriv L α (fun w : LCIdx k → ℝ => Complex.exp (-∑ ι : LCIdx k, z ι * (w ι : ℂ))) v =
        (∏ ι ∈ L.toFinset, (-z ι) ^ (α ι)) * Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ)) := by
    intro L hL
    induction L with
    | nil => intro v; simp [listMultiDeriv_nil]
    | cons κ tl ih =>
      rcases List.nodup_cons.mp hL with ⟨hκ, htl⟩
      intro v
      rw [listMultiDeriv_cons]
      have heq : listMultiDeriv tl α (fun w : LCIdx k → ℝ => Complex.exp (-∑ ι : LCIdx k, z ι * (w ι : ℂ))) =
          fun w => (∏ ι ∈ tl.toFinset, (-z ι) ^ (α ι)) * Complex.exp (-∑ ι : LCIdx k, z ι * (w ι : ℂ)) :=
        funext (ih htl)
      rw [heq]
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : LCIdx k → ℝ => Complex.exp (-∑ ι : LCIdx k, z ι * (w ι : ℂ))) Set.univ := by
        have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun w : LCIdx k → ℝ => -∑ ι : LCIdx k, z ι * (w ι : ℂ)) :=
          (ContDiff.sum fun ι _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ι))).neg
        exact (Complex.contDiff_exp.comp hlin).contDiffOn
      rw [osCoordDerivIter_const_mul κ _ isOpen_univ (α κ) (Set.mem_univ v) hcd, osCoordDerivIter_exp_linear,
        List.toFinset_cons, Finset.prod_insert (by simpa using hκ)]; ring
  have htoFin : (lcIdxList k).toFinset = Finset.univ := by ext ι; simp [mem_lcIdxList]
  simpa only [lcMultiDeriv, htoFin] using hlist (lcIdxList k) (lcIdxList_nodup k) u

/-- **Diagonal Lightcone Exponential Identity:** the sign `(-1)^{2 k d}` is `+1`. -/
theorem lcDiagDeriv_exp {k : ℕ} (d : ℕ) (z : LCIdx k → ℂ) (u : LCIdx k → ℝ) :
    lcDiagDeriv d (fun v : LCIdx k → ℝ => Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ))) u =
      (∏ ι : LCIdx k, (z ι) ^ d) * Complex.exp (-∑ ι : LCIdx k, z ι * (u ι : ℂ)) := by
  unfold lcDiagDeriv
  rw [lcMultiDeriv_exp]
  congr 1
  have hneg : ∏ ι : LCIdx k, (-z ι) ^ d =
      ((-1 : ℂ) ^ d) ^ Fintype.card (LCIdx k) * ∏ ι : LCIdx k, (z ι) ^ d := by
    calc ∏ ι : LCIdx k, (-z ι) ^ d
        = ∏ ι : LCIdx k, ((-1 : ℂ) ^ d * (z ι) ^ d) :=
          Finset.prod_congr rfl fun ι _ => by rw [neg_eq_neg_one_mul, mul_pow]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hneg, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    show d * (k * 2) = 2 * (d * k) by ring, pow_mul]
  norm_num

/-- Composition with the coordinate sum `u ↦ h (∑ ι, u ι)`. -/
lemma osCoordDeriv_comp_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    {h : ℝ → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (u : ι → ℝ) :
    osCoordDeriv κ (fun v : ι → ℝ => h (∑ i : ι, v i)) u = deriv h (∑ i : ι, u i) := by
  let S : (ι → ℝ) →L[ℝ] ℝ := ∑ i : ι, ContinuousLinearMap.proj (R := ℝ) i
  have hS (v : ι → ℝ) : S v = ∑ i : ι, v i := by
    simp [S]
  have hhd : HasFDerivAt (fun v : ι → ℝ => h (S v))
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv h (S u))).comp S) u :=
    (hh.differentiable (by simp) (S u)).hasDerivAt.hasFDerivAt.comp u S.hasFDerivAt
  have heq : (fun v : ι → ℝ => h (∑ i : ι, v i)) = fun v => h (S v) := funext fun v => by rw [hS]
  unfold osCoordDeriv
  rw [heq, hhd.fderiv]
  change (S (Pi.single κ (1 : ℝ))) • deriv h (S u) = _
  rw [hS, hS]
  have hsingle : (∑ i : ι, ((Pi.single κ (1 : ℝ) : ι → ℝ) i : ℝ)) = 1 := by
    rw [Finset.sum_eq_single κ]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hm; exact absurd (Finset.mem_univ κ) hm
  rw [hsingle, one_smul]

private lemma contDiff_iteratedDeriv_infty {h : ℝ → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n h)
  | 0 => by simpa [iteratedDeriv_zero] using hh
  | n + 1 => by
    rw [iteratedDeriv_succ]
    have h1 := contDiff_iteratedDeriv_infty hh n
    have h2 : deriv (iteratedDeriv n h) = fun x => fderiv ℝ (iteratedDeriv n h) x (1 : ℝ) := by
      ext x; rw [fderiv_eq_smul_deriv (1 : ℝ), one_smul]
    rw [h2]
    exact (h1.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const

private lemma iteratedDeriv_comp_add (h : ℝ → ℂ) :
    ∀ m n : ℕ, iteratedDeriv m (iteratedDeriv n h) = iteratedDeriv (m + n) h
  | 0, n => by simp [iteratedDeriv_zero]
  | m + 1, n => by rw [iteratedDeriv_succ, iteratedDeriv_comp_add h m n, Nat.succ_add, iteratedDeriv_succ]

theorem lcMultiDeriv_comp_sum {k : ℕ} (α : LCIdx k → ℕ) {h : ℝ → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (u : LCIdx k → ℝ) :
    lcMultiDeriv α (fun v : LCIdx k → ℝ => h (∑ ι : LCIdx k, v ι)) u =
      iteratedDeriv (∑ ι : LCIdx k, α ι) h (∑ ι : LCIdx k, u ι) := by
  have hiter : ∀ (κ : LCIdx k) (n : ℕ) (g : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ v : LCIdx k → ℝ, osCoordDerivIter κ n (fun w => g (∑ ι, w ι)) v =
        iteratedDeriv n g (∑ ι, v ι) := by
    intro κ n; induction n with
    | zero => intro g _ v; simp [osCoordDerivIter_zero_order]
    | succ n ih =>
      intro g hg v; rw [osCoordDerivIter_succ]
      rw [show osCoordDerivIter κ n (fun w => g (∑ ι, w ι)) = fun w => iteratedDeriv n g (∑ ι, w ι) from funext (ih g hg)]
      rw [osCoordDeriv_comp_sum κ (contDiff_iteratedDeriv_infty hg n), ← iteratedDeriv_succ]
  have hlist : ∀ (L : List (LCIdx k)) (_hL : L.Nodup) (v : LCIdx k → ℝ),
      listMultiDeriv L α (fun w => h (∑ ι, w ι)) v =
        iteratedDeriv (∑ ι ∈ L.toFinset, α ι) h (∑ ι, v ι) := by
    intro L hL; induction L with
    | nil => intro v; simp [listMultiDeriv_nil]
    | cons κ tl ih =>
      rcases List.nodup_cons.mp hL with ⟨hκ, htl⟩; intro v; rw [listMultiDeriv_cons]
      rw [show listMultiDeriv tl α (fun w => h (∑ ι, w ι)) =
        fun w => iteratedDeriv (∑ ι ∈ tl.toFinset, α ι) h (∑ ι, w ι) from funext (ih htl)]
      rw [hiter κ (α κ) _ (contDiff_iteratedDeriv_infty hh _), iteratedDeriv_comp_add,
        List.toFinset_cons, Finset.sum_insert (by simpa using hκ)]
  have htoFin : (lcIdxList k).toFinset = Finset.univ := by ext ι; simp [mem_lcIdxList]
  simpa only [lcMultiDeriv, htoFin] using hlist (lcIdxList k) (lcIdxList_nodup k) u

end

end SymmetryPhysics.QFT2D.Phi42D
