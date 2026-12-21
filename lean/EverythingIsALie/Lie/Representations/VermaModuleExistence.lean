/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import EverythingIsALie.Lie.Representations.HighestWeight
/-!
# Verma Modules and Existence of Irreducible Highest-Weight Modules
Constructs `VermaModule b lam` over `UniversalEnvelopingAlgebra K L` and its unique irreducible
highest-weight quotient `SimpleHighestWeight b lam` for every `lam : Module.Dual K H`, with
unconditional non-triviality (`vermaGen_ne_zero`) via a PBW-free polynomial realization.
-/
namespace EverythingIsALie.Lie.VermaModuleExistence
noncomputable section
open LieAlgebra LieAlgebra.IsKilling LieModule Module EverythingIsALie.Lie.HighestWeight
open Finsupp (single linearCombination mem_support_iff support_add support_single_subset lhom_ext')
open Submodule (projectionOnto projectionOnto_apply_left projectionOnto_apply_right)
open LieSubmodule (mem_iSup_of_mem mem_sup_left mem_sup_right)

/-! ### 1. PBW-free polynomial realization from a Lie splitting `L = N ⊕ B` -/
section PolyVerma
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {N B : LieSubalgebra K L} (hNB : IsCompl N.toSubmodule B.toSubmodule)
  {r : ℕ} (y : Basis (Fin r) K N) (χ : B →ₗ[K] K)
private abbrev Mon (r : ℕ) := Fin r →₀ ℕ
private abbrev Poly (K : Type*) [Zero K] (r : ℕ) := (Fin r →₀ ℕ) →₀ K
private def mdeg {r : ℕ} (m : Mon r) : ℕ := m.sum fun _ k ↦ k
private abbrev mon (K : Type*) [Semiring K] {r : ℕ} (m : Mon r) : Poly K r := single m 1
private def polyLe (K : Type*) [Field K] (r n : ℕ) : Submodule K (Poly K r) :=
  { carrier := {p | ∀ m ∈ p.support, mdeg m ≤ n}, zero_mem' := fun _ h ↦ by simp at h
    add_mem' := fun hp hq m hm ↦ (Finset.mem_union.mp (support_add hm)).elim (hp m) (hq m)
    smul_mem' := fun _ _ hp m hm ↦ hp m (Finsupp.support_smul hm) }
local notation "P" => Poly K r
local notation "e" => mon K
private lemma mdeg_single_add {r : ℕ} (i : Fin r) (m : Mon r) :
    mdeg (single i 1 + m) = mdeg m + 1 := by
  rw [mdeg, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl, add_comm]; rfl
private lemma mdeg_eq_zero_iff {r : ℕ} {m : Mon r} : mdeg m = 0 ↔ m = 0 :=
  ⟨fun h ↦ Finsupp.ext fun i ↦ by
    by_contra hi; have h0 : m i ≠ 0 := by simpa using hi
    have : m i ≤ mdeg m := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
      (mem_support_iff.mpr h0)
    omega, fun h ↦ by simp [h, mdeg]⟩
private lemma mon_mem_polyLe {n : ℕ} {m : Mon r} (hm : mdeg m ≤ n) : e m ∈ polyLe K r n :=
  fun _ h ↦ (Finset.mem_singleton.mp (support_single_subset h)) ▸ hm
private def minVar {r : ℕ} (m : Mon r) (hm : m ≠ 0) : Fin r :=
  m.support.min' (Finsupp.support_nonempty_iff.mpr hm)
private def mtail {r : ℕ} (m : Mon r) (hm : m ≠ 0) : Mon r := m - single (minVar m hm) 1
private lemma single_add_mtail {r : ℕ} {m : Mon r} (hm : m ≠ 0) :
    single (minVar m hm) 1 + mtail m hm = m := by
  ext k; by_cases hk : k = minVar m hm
  · subst hk; simp only [Finsupp.add_apply, Finsupp.single_eq_same, mtail, Finsupp.tsub_apply]
    exact Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp (Finset.min'_mem _ _)))
  · simp [mtail, Ne.symm hk]
private lemma mdeg_mtail {r : ℕ} {m : Mon r} (hm : m ≠ 0) : mdeg (mtail m hm) + 1 = mdeg m := by
  rw [← mdeg_single_add (minVar m hm), single_add_mtail hm]
private lemma minVar_le_mtail {r : ℕ} {m : Mon r} (hm : m ≠ 0) {k : Fin r}
    (hk : k ∈ (mtail m hm).support) : minVar m hm ≤ k :=
  Finset.min'_le _ _ (mem_support_iff.mpr fun h0 ↦ mem_support_iff.mp hk (by simp [mtail, h0]))
private lemma single_add_ne_zero {r : ℕ} (i : Fin r) (m : Mon r) : single i 1 + m ≠ 0 :=
  fun h ↦ by have := DFunLike.congr_fun h i; simp at this
private lemma minVar_single_add {r : ℕ} {i : Fin r} {m : Mon r} (hi : ∀ k ∈ m.support, i ≤ k)
    (h : single i 1 + m ≠ 0) : minVar (single i 1 + m) h = i :=
  le_antisymm (Finset.min'_le _ _ (mem_support_iff.mpr (by simp))) <| (Finset.mem_union.mp
    (support_add (Finset.min'_mem _ (Finsupp.support_nonempty_iff.mpr h)))).elim
    (fun h1 ↦ (Finset.mem_singleton.mp (support_single_subset h1)).ge) (hi _)
private lemma le_single_add_mtail {r : ℕ} {m : Mon r} (hm : m ≠ 0) {s t : Fin r}
    (hjs : minVar m hm < s) (ht : t ∈ (single s 1 + mtail m hm).support) : minVar m hm ≤ t :=
  (Finset.mem_union.mp (support_add ht)).elim
    (fun h1 ↦ (Finset.mem_singleton.mp (support_single_subset h1)) ▸ hjs.le) (minVar_le_mtail hm)
private lemma polyLe_ind {n : ℕ} {Q : P → Prop} (h0 : Q 0) (ha : ∀ p q, Q p → Q q → Q (p + q))
    (hs : ∀ (c : K) p, Q p → Q (c • p)) (hm : ∀ m, mdeg m ≤ n → Q (e m)) {p : P}
    (hp : p ∈ polyLe K r n) : Q p :=
  (Finsupp.sum_single p) ▸ Finset.sum_induction _ _ ha h0 fun m h ↦
    (show single m (p m) = p m • e m by simp [Finsupp.smul_single]) ▸ hs _ _ (hm m (hp m h))
include hNB in
private lemma nb_ind {Q : L → Prop} (h0 : Q 0) (ha : ∀ u v, Q u → Q v → Q (u + v))
    (hs : ∀ (c : K) u, Q u → Q (c • u)) (hY : ∀ i, Q (y i : L)) (hB : ∀ b : B, Q (b : L))
    (x : L) : Q x := by
  let πN := N.toSubmodule.projectionOnto B.toSubmodule hNB
  have hx : (πN x : L) + (B.toSubmodule.projectionOnto N.toSubmodule hNB.symm x : L) = x := by
    simpa [πN, Submodule.coe_projectionOnto_apply] using
      Submodule.projection_add_projection_eq_self hNB x
  rw [← hx]; refine ha _ _ ?_ (hB _)
  rw [← y.sum_repr (πN x), AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_induction _ _ ha h0 fun i _ ↦ hs _ _ (hY i)
private def mkLin {V : Type*} [AddCommGroup V] [Module K V] (f : V → Mon r → P)
    (ha : ∀ a b m, f (a + b) m = f a m + f b m) (hs : ∀ (c : K) a m, f (c • a) m = c • f a m) :
    V →ₗ[K] (P →ₗ[K] P) :=
  { toFun := fun v ↦ linearCombination K (f v)
    map_add' := fun _ _ ↦ lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp [ha]
    map_smul' := fun _ _ ↦ lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp [hs] }
private def combineNB (fY : Fin r → (P →ₗ[K] P)) (fB : B →ₗ[K] (P →ₗ[K] P)) :
    L →ₗ[K] (P →ₗ[K] P) :=
  (y.constr K fY).comp (N.toSubmodule.projectionOnto B.toSubmodule hNB) +
    fB.comp (B.toSubmodule.projectionOnto N.toSubmodule hNB.symm)
private lemma combineNB_y (fY fB) (i : Fin r) : combineNB hNB y fY fB (y i : L) = fY i := by
  simp [combineNB, projectionOnto_apply_left hNB (y i), projectionOnto_apply_right hNB.symm (y i)]
private lemma combineNB_B (fY fB) (b : B) : combineNB hNB y fY fB (b : L) = fB b := by
  simp [combineNB, projectionOnto_apply_right hNB b, projectionOnto_apply_left hNB.symm b]
private def actStepB (prev : L →ₗ[K] (P →ₗ[K] P)) (n : ℕ) : B →ₗ[K] (P →ₗ[K] P) :=
  mkLin (fun b m ↦ if mdeg m ≤ n then prev (b : L) (e m)
    else if hm : mdeg m = n + 1 then
      have hne : m ≠ 0 := fun h0 ↦ by simp [h0, mdeg] at hm
      prev (y (minVar m hne) : L) (prev (b : L) (e (mtail m hne))) +
        prev ⁅(b : L), (y (minVar m hne) : L)⁆ (e (mtail m hne))
    else 0)
    (fun b₁ b₂ _ ↦ by
      split_ifs <;> first | exact map_add (prev.flip _) b₁.1 b₂.1 |
        (change prev _ (prev (b₁.1 + b₂.1) _) + prev ⁅b₁.1 + b₂.1, _⁆ _ = _
         simp only [map_add, LinearMap.add_apply, add_lie]; abel) | simp)
    (fun c b _ ↦ by
      split_ifs <;> first | exact map_smul (prev.flip _) c b.1 |
        (change prev _ (prev (c • b.1) _) + prev ⁅c • b.1, _⁆ _ = _
         simp only [map_smul, LinearMap.smul_apply, smul_lie, smul_add]) | simp)
private def actStep : ℕ → L →ₗ[K] (P →ₗ[K] P)
  | 0 => combineNB hNB y (fun i ↦ linearCombination K fun m ↦ if m = 0 then e (single i 1) else 0)
      (mkLin (fun b m ↦ if m = 0 then χ b • e 0 else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp [add_smul]) (fun _ _ _ ↦ by split_ifs <;> simp))
  | n + 1 => let prev := actStep n; combineNB hNB y (fun i ↦ linearCombination K fun m ↦
      if mdeg m ≤ n then prev (y i : L) (e m)
      else if hm : mdeg m = n + 1 then
        have hne : m ≠ 0 := fun h0 ↦ by simp [h0, mdeg] at hm
        if i ≤ minVar m hne then e (single i 1 + m) else e (single i 1 + m) +
          prev (y (minVar m hne) : L) (prev (y i : L) (e (mtail m hne)) -
            e (single i 1 + mtail m hne)) +
          prev ⁅(y i : L), (y (minVar m hne) : L)⁆ (e (mtail m hne))
      else 0) (actStepB y prev n)
local notation "S" => actStep hNB y χ
private def actInf : L →ₗ[K] (P →ₗ[K] P) :=
  mkLin (fun x m ↦ S (mdeg m) x (e m)) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
local notation "A" => actInf hNB y χ
private lemma actInf_mon (x m) : A x (e m) = S (mdeg m) x (e m) := by simp [actInf, mkLin]
private lemma actInf_eq_actStep {n : ℕ} (x : L) {p : P} (hp : p ∈ polyLe K r n) : A x p = S n x p :=
  polyLe_ind (Q := fun q ↦ A x q = S n x q) (by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ h ↦ by simp [h]) (fun m hm ↦ by
      clear hp; rw [actInf_mon]; induction n, hm using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [ih]; exact nb_ind hNB y (Q := fun z ↦ S k z (e m) = S (k + 1) z (e m))
          (by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ h ↦ by simp [h])
          (fun i ↦ by simp [actStep, combineNB_y, hk])
          (fun b ↦ by simp [actStep, combineNB_B, actStepB, mkLin, hk]) x) hp
private lemma actInf_deg_bounds (n : ℕ) :
    (∀ b : B, ∀ m : Mon r, mdeg m ≤ n → A (b : L) (e m) ∈ polyLe K r (mdeg m)) ∧
    (∀ i : Fin r, ∀ m : Mon r, mdeg m ≤ n →
      A (y i : L) (e m) - e (single i 1 + m) ∈ polyLe K r (mdeg m)) := by
  have hle {a c} (h : a ≤ c) : polyLe K r a ≤ polyLe K r c := fun _ hp m hm ↦ (hp m hm).trans h
  induction n with
  | zero =>
    refine ⟨fun b m hm ↦ ?_, fun i m hm ↦ ?_⟩ <;>
    · obtain rfl : m = 0 := mdeg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
      rw [actInf_mon, show mdeg (0 : Mon r) = 0 by simp [mdeg]]
      first | (simp only [actStep, combineNB_B, mkLin, Finsupp.linearCombination_single, one_smul,
                 LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
               exact (polyLe K r 0).smul_mem (χ b) (mon_mem_polyLe (by simp [mdeg])))
            | simp [actStep, combineNB_y]
  | succ n ih =>
    have hL (x : L) {p} (hp : p ∈ polyLe K r n) : S n x p ∈ polyLe K r (n + 1) :=
      (actInf_eq_actStep hNB y χ x hp) ▸ polyLe_ind (Q := fun q ↦ A x q ∈ polyLe K r (n + 1))
        (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
        (fun c _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) (fun m hmn ↦
          nb_ind hNB y (Q := fun z ↦ A z (e m) ∈ polyLe K r (n + 1)) (by simp)
            (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂)
            (fun c _ h ↦ by simp only [map_smul, LinearMap.smul_apply]
                            exact (polyLe K r _).smul_mem c h)
            (fun i ↦ (show A (y i) (e m) = (A (y i) (e m) - e (single i 1 + m)) + e (single i 1 + m)
              by abel) ▸ add_mem (hle (by omega) (ih.2 i m hmn))
              (mon_mem_polyLe (by rw [mdeg_single_add]; omega)))
            (fun b ↦ hle (by omega) (ih.1 b m hmn)) x) hp
    refine ⟨fun b m hm ↦ (Nat.lt_or_eq_of_le hm).elim (fun h ↦ ih.1 b m (Nat.lt_succ_iff.mp h))
        fun heq ↦ ?_, fun i m hm ↦ (Nat.lt_or_eq_of_le hm).elim
        (fun h ↦ ih.2 i m (Nat.lt_succ_iff.mp h)) fun heq ↦ ?_⟩ <;>
    · have hne : m ≠ 0 := fun h0 ↦ by simp [h0, mdeg] at heq
      have hd' : mdeg (mtail m hne) = n := by have := mdeg_mtail hne; omega
      have hact {k} (u) {q} (hq : q ∈ polyLe K r k) := actInf_eq_actStep hNB y χ u hq
      rw [actInf_mon, heq]
      first
      | (simp only [actStep, combineNB_B, actStepB, mkLin, Finsupp.linearCombination_single,
          one_smul, LinearMap.coe_mk, AddHom.coe_mk, heq, Nat.not_succ_le_self, ↓reduceIte,
          ↓reduceDIte]
         have h1 : S n (b : L) (e (mtail m hne)) ∈ polyLe K r n := by
           rw [← hact (b : L) (mon_mem_polyLe hd'.le), ← hd']; exact ih.1 b _ hd'.le
         exact add_mem (hL _ h1) (hL _ (mon_mem_polyLe hd'.le)))
      | (simp only [actStep, combineNB_y, Finsupp.linearCombination_single, one_smul, heq,
          Nat.not_succ_le_self, ↓reduceIte, ↓reduceDIte]; split_ifs
         · rw [sub_self]; exact zero_mem _
         · rw [add_assoc, add_sub_cancel_left]
           have h1 : S n (y i : L) (e (mtail m hne)) - e (single i 1 + mtail m hne) ∈
               polyLe K r n := by
             rw [← hact (y i : L) (mon_mem_polyLe hd'.le), ← hd']; exact ih.2 i _ hd'.le
           exact add_mem (hL _ h1) (hL _ (mon_mem_polyLe hd'.le)))
private lemma actInf_y_le (i : Fin r) {m : Mon r} (hi : ∀ k ∈ m.support, i ≤ k) :
    A (y i : L) (e m) = e (single i 1 + m) := by
  by_cases hm : m = 0
  · subst hm; rw [actInf_mon, show mdeg (0 : Mon r) = 0 by simp [mdeg]]; simp [actStep, combineNB_y]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt mdeg_eq_zero_iff.mp hm)
    have hle : i ≤ minVar m hm := hi _ (Finset.min'_mem _ _)
    rw [actInf_mon, hn]; simp [actStep, combineNB_y, hn, hle]
private abbrev lieComm (f : L →ₗ[K] (P →ₗ[K] P)) (x z : L) (p : P) : Prop :=
  f x (f z p) - f z (f x p) = f ⁅x, z⁆ p
private lemma comm_step {f : L →ₗ[K] (P →ₗ[K] P)} (a b c : L) (v : P)
    (hac : lieComm f a c v) (hbc : lieComm f b c v) (hac' : lieComm f a c (f b v))
    (hbc' : lieComm f b c (f a v)) (hab : lieComm f a b v) (h1 : lieComm f ⁅a, c⁆ b v)
    (h2 : lieComm f a ⁅b, c⁆ v) (h3 : lieComm f ⁅a, b⁆ c v) : lieComm f a b (f c v) := by
  have hjac : ⁅⁅a, c⁆, b⁆ + ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ := by
    rw [leibniz_lie, ← lie_skew ⁅a, c⁆ b]; abel
  dsimp [lieComm] at *
  rw [eq_add_of_sub_eq' hbc, eq_add_of_sub_eq' hac, map_add, map_add, eq_add_of_sub_eq' hac',
    eq_add_of_sub_eq' hbc', eq_add_of_sub_eq' h3, ← hjac, map_add, LinearMap.add_apply,
    ← h1, ← h2, ← hab, map_sub]; abel
private lemma actInf_B_zero (b : B) : A (b : L) (e 0) = χ b • e 0 := by
  rw [actInf_mon, show mdeg (0 : Mon r) = 0 by simp [mdeg]]; simp [actStep, combineNB_B, mkLin]
private lemma actInf_lie (hχ : ∀ b₁ b₂ : B, χ ⁅b₁, b₂⁆ = 0) :
    ∀ (x z : L) (p : P), lieComm A x z p := by
  let J := lieComm A; have hbd := actInf_deg_bounds hNB y χ
  have hact {k} (u) {q} (hq : q ∈ polyLe K r k) := actInf_eq_actStep hNB y χ u hq
  have hsymm {x z p} (h : J x z p) : J z x p := by
    dsimp [J, lieComm] at h ⊢; rw [← lie_skew z x, map_neg, LinearMap.neg_apply, ← h]; abel
  have hadd {x z p q} (hp : J x z p) (hq : J x z q) : J x z (p + q) := by
    dsimp [J, lieComm] at hp hq ⊢; simp only [map_add]; rw [← hp, ← hq]; abel
  have hpoly {n x z} (h : ∀ m, mdeg m ≤ n → J x z (e m)) : ∀ p ∈ polyLe K r n, J x z p :=
    fun _ hp ↦ polyLe_ind (Q := J x z) (by simp [J, lieComm]) (fun _ _ ↦ hadd)
      (fun _ _ hq ↦ by dsimp [J, lieComm] at hq ⊢; simp only [map_smul, ← smul_sub, hq]) h hp
  have hbil {p} (hBB : ∀ b₁ b₂ : B, J (b₁ : L) (b₂ : L) p)
      (hBy : ∀ b : B, ∀ i : Fin r, J (b : L) (y i : L) p)
      (hyy : ∀ i k : Fin r, J (y i : L) (y k : L) p) (u v : L) : J u v p := by
    have hL (u' v' : L) (hB : ∀ b : B, J (b : L) v' p) (hY : ∀ i, J (y i : L) v' p) :=
      nb_ind hNB y (Q := fun w ↦ J w v' p) (by simp [J, lieComm])
        (fun _ _ ha hc ↦ by
          simp only [J, lieComm, map_add, LinearMap.add_apply, add_lie] at ha hc ⊢
          rw [← ha, ← hc]; abel)
        (fun _ _ ha ↦ by
          simp only [J, lieComm, map_smul, LinearMap.smul_apply, smul_lie] at ha ⊢
          rw [← smul_sub, ha]) hY hB u'
    exact hL u v (fun b ↦ hsymm (hL v b (fun b' ↦ hsymm (hBB b b')) (fun i ↦ hsymm (hBy b i))))
      (fun i ↦ hsymm (hL v (y i) (fun b ↦ hBy b i) (fun k ↦ hsymm (hyy i k))))
  have hBy_le (b : B) (i : Fin r) (m : Mon r) (hi : ∀ k ∈ m.support, i ≤ k) :
      J (b : L) (y i : L) (e m) := by
    dsimp [J, lieComm]; have hne := single_add_ne_zero i m; have hmv := minVar_single_add hi hne
    have hmt : mtail (single i 1 + m) hne = m := by ext k; simp [mtail, hmv]
    rw [actInf_y_le hNB y χ i hi, actInf_mon, mdeg_single_add]
    simp only [actStep, combineNB_B, actStepB, mkLin, Finsupp.linearCombination_single, one_smul,
      LinearMap.coe_mk, AddHom.coe_mk, mdeg_single_add, Nat.not_succ_le_self, ↓reduceIte,
      ↓reduceDIte, hmv, hmt]
    rw [← hact (b : L) (mon_mem_polyLe le_rfl), ← hact _ ((hbd _).1 b m le_rfl),
      ← hact _ (mon_mem_polyLe le_rfl)]; abel
  have hyy_le {i k : Fin r} (hki : k < i) (m : Mon r) (hk : ∀ t ∈ m.support, k ≤ t) :
      J (y i : L) (y k : L) (e m) := by
    dsimp [J, lieComm]; have hne := single_add_ne_zero k m; have hmv := minVar_single_add hk hne
    have hmt : mtail (single k 1 + m) hne = m := by ext t; simp [mtail, hmv]
    have h4 : A (y k : L) (e (single i 1 + m)) = e (single i 1 + (single k 1 + m)) := by
      rw [actInf_y_le hNB y χ k (fun t ht ↦ (Finset.mem_union.mp (support_add ht)).elim
        (fun h1 ↦ (Finset.mem_singleton.mp (support_single_subset h1)) ▸ hki.le) (hk t)),
        add_left_comm]
    rw [actInf_y_le hNB y χ k hk, actInf_mon, mdeg_single_add]
    simp only [actStep, combineNB_y, Finsupp.linearCombination_single, one_smul, mdeg_single_add,
      Nat.not_succ_le_self, ↓reduceIte, ↓reduceDIte, hmv, hmt, not_le.mpr hki]
    rw [← hact (y i : L) (mon_mem_polyLe le_rfl), ← hact _ (mon_mem_polyLe le_rfl),
      ← hact _ ((hbd _).2 i m le_rfl), map_sub, h4]; abel
  have hmain : ∀ n : ℕ, ∀ x z : L, ∀ m : Mon r, mdeg m ≤ n → J x z (e m) := fun n ↦ by
    induction n with
    | zero =>
      intro x z m hm; obtain rfl : m = 0 := mdeg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
      refine hbil (fun b₁ b₂ ↦ ?_) (fun b i ↦ hBy_le b i 0 (by simp)) (fun i k ↦
        (lt_trichotomy k i).elim (fun h ↦ hyy_le h 0 (by simp)) fun h ↦
          h.elim (fun h ↦ h ▸ by simp [J, lieComm]) (fun h ↦ hsymm (hyy_le h 0 (by simp)))) x z
      dsimp [J, lieComm]; have h0B := actInf_B_zero hNB y χ
      rw [h0B b₂, h0B b₁, map_smul, map_smul, h0B b₁, h0B b₂, show ⁅(b₁ : L), (b₂ : L)⁆ =
        (⁅b₁, b₂⁆ : B) from rfl, h0B ⁅b₁, b₂⁆, hχ b₁ b₂, zero_smul, smul_smul, smul_smul,
        mul_comm, sub_self]
    | succ n ih =>
      have ihP (x z p) (hp : p ∈ polyLe K r n) : J x z p := hpoly (ih x z) p hp
      intro x z m hm; rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · exact ih x z m (Nat.lt_succ_iff.mp hlt)
      · have hne : m ≠ 0 := fun h0 ↦ by simp [h0, mdeg] at heq
        have hd' : mdeg (mtail m hne) = n := by have := mdeg_mtail hne; omega
        set j := minVar m hne; set m' := mtail m hne
        have hmon : e m = A (y j : L) (e m') := by
          rw [actInf_y_le hNB y χ j (fun _ hk ↦ minVar_le_mtail hne hk), single_add_mtail hne]
        have ih' (u v) : J u v (e m') := ih u v m' hd'.le
        have hcs (a b : L) (h1 : J a (y j : L) (A b (e m'))) (h2 : J b (y j : L) (A a (e m'))) :=
          hmon ▸ comm_step a b (y j) (e m') (ih' _ _) (ih' _ _) h1 h2 (ih' _ _) (ih' _ _)
            (ih' _ _) (ih' _ _)
        have hlift (a : L) (s : Fin r) (htop : J a (y j : L) (e (single s 1 + m'))) :
            J a (y j : L) (A (y s : L) (e m')) := (show A (y s : L) (e m') = e (single s 1 + m') +
            (A (y s : L) (e m') - e (single s 1 + m')) by abel) ▸
            hadd htop (ihP _ _ _ (hd' ▸ (hbd _).2 s m' le_rfl))
        have hlt_yy {i k : Fin r} (hki : k < i) : J (y i : L) (y k : L) (e m) := by
          by_cases hk : ∀ t ∈ m.support, k ≤ t; · exact hyy_le hki m hk
          push Not at hk; obtain ⟨t, ht, htk⟩ := hk
          have hjk : j < k := lt_of_le_of_lt (Finset.min'_le _ _ ht) htk
          exact hcs (y i) (y k)
            (hlift _ k (hyy_le (hjk.trans hki) _ (fun _ ht' ↦ le_single_add_mtail hne hjk ht')))
            (hlift _ i (hyy_le hjk _ (fun _ ht' ↦ le_single_add_mtail hne (hjk.trans hki) ht')))
        refine hbil (fun b₁ b₂ ↦ hcs b₁ b₂ (ihP _ _ _ (hd' ▸ (hbd _).1 b₂ m' le_rfl))
            (ihP _ _ _ (hd' ▸ (hbd _).1 b₁ m' le_rfl))) (fun b i ↦ ?_)
          (fun i k ↦ (lt_trichotomy k i).elim (fun h ↦ hlt_yy h) fun h ↦
            h.elim (fun h ↦ h ▸ by simp [J, lieComm]) (fun h ↦ hsymm (hlt_yy h))) x z
        by_cases hi : ∀ t ∈ m.support, i ≤ t; · exact hBy_le b i m hi
        push Not at hi; obtain ⟨t, ht, hti⟩ := hi
        have hji : j < i := lt_of_le_of_lt (Finset.min'_le _ _ ht) hti
        exact hcs b (y i) (hlift _ i (hBy_le b j _ (fun _ ht' ↦ le_single_add_mtail hne hji ht')))
          (ihP _ _ _ (hd' ▸ (hbd _).1 b m' le_rfl))
  exact fun x z p ↦ hpoly (hmain (p.support.sup mdeg) x z) p (fun _ hm ↦ Finset.le_sup hm)
attribute [local instance 100] LieRing.ofAssociativeRing in
private def polyVermaRep (hχ : ∀ b₁ b₂ : B, χ ⁅b₁, b₂⁆ = 0) : L →ₗ⁅K⁆ Module.End K P :=
  { A with map_lie' := fun {_ _} ↦ LinearMap.ext fun p ↦ (actInf_lie hNB y χ hχ _ _ p).symm }
private lemma polyVermaRep_B_mon_zero (hχ : ∀ b₁ b₂ : B, χ ⁅b₁, b₂⁆ = 0) (b : B) :
    polyVermaRep hNB y χ hχ (b : L) (e (0 : Mon r)) = χ b • e 0 := actInf_B_zero hNB y χ b
end PolyVerma
/-! ### 2. Triangular Lie subalgebras and the Borel character -/
section Triangular
private lemma biSup_ind {K H M ι : Type*} [CommRing K] [LieRing H] [LieAlgebra K H]
    [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M] {p : ι → Prop}
    {f : ι → LieSubmodule K H M} (Q : M → Prop) (h0 : Q 0) (ha : ∀ x y, Q x → Q y → Q (x + y))
    (hm : ∀ i, p i → ∀ x ∈ f i, Q x) {x : M} (hx : x ∈ ⨆ (i) (_ : p i), f i) : Q x := by
  induction hx using LieSubmodule.iSup_induction' with
  | zero => exact h0 | add _ _ _ _ h₁ h₂ => exact ha _ _ h₁ h₂
  | mem i _ hy => induction hy using LieSubmodule.iSup_induction' with
    | zero => exact h0 | add _ _ _ _ h₁ h₂ => exact ha _ _ h₁ h₂ | mem hi z hz => exact hm i hi z hz
private lemma codisj_of_sup_eq {K H M : Type*} [CommRing K] [LieRing H] [LieAlgebra K H]
    [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
    (A B : LieSubmodule K H M) (h : A ⊔ B = ⊤) : Codisjoint A.toSubmodule B.toSubmodule := by
  rw [codisjoint_iff, ← LieSubmodule.sup_toSubmodule, h, LieSubmodule.top_toSubmodule]
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] (b : (rootSystem H).Base)
private def rootSignSub (s : Bool) : LieSubmodule K H L :=
  ⨆ (γ : H.root) (_ : b.IsPos γ ↔ s = true), rootSpace H γ.1
private lemma rootSign_lie_mem (s : Bool) {x y : L} (hx : x ∈ rootSignSub b s)
    (hy : y ∈ rootSignSub b s) : ⁅x, y⁆ ∈ rootSignSub b s := by
  refine biSup_ind (fun u ↦ ⁅u, y⁆ ∈ rootSignSub b s) (by simp)
    (fun _ _ h₁ h₂ ↦ by rw [add_lie]; exact add_mem h₁ h₂) (fun α hα u hu ↦ biSup_ind
      (fun v ↦ ⁅u, v⁆ ∈ rootSignSub b s) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [lie_add]; exact add_mem h₁ h₂) (fun β hβ v hv ↦ ?_) hy) hx
  by_cases huv : ⁅u, v⁆ = 0; · simp [huv]
  have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv
  let γ : Weight K H L := ⟨(α.1 : H → K) + β.1, fun hb ↦ huv (by simpa [hb] using hmem)⟩
  have hpos (δ : H.root) (hδ : b.IsPos δ ↔ s = true) :
      if s then 0 < b.height δ else b.height δ < 0 := by
    cases s <;> [exact lt_of_le_of_ne (not_lt.mp fun p ↦ by simpa using hδ.mp p)
      (b.height_ne_zero δ); exact hδ.mpr rfl]
  have hα' := hpos α hα; have hβ' := hpos β hβ
  have hγ_ne : γ.IsNonZero := fun h0 ↦ (by cases s <;> simp_all <;> omega :
      b.height α + b.height β ≠ 0) <| Int.cast_injective (α := K) <| by
    have hw := congrArg (weightHeight b) (show (rootSystem H).root α + (rootSystem H).root β = 0 by
      ext h; exact congrFun h0.eq h)
    rw [map_add, weightHeight_root, weightHeight_root, map_zero] at hw; push_cast; exact hw
  let γ' : H.root := ⟨γ, by simpa [LieSubalgebra.root] using hγ_ne⟩
  refine mem_iSup_of_mem γ' (mem_iSup_of_mem ?_ hmem)
  rw [b.isPos_iff, b.height_add (by ext; rfl : (rootSystem H).root γ' = _ + _)]
  cases s <;> simp_all <;> omega
private lemma rootSign_lie_mem_eq (s : Bool) {M : LieSubmodule K H L} (h : M = rootSignSub b s)
    {x y : L} (hx : x ∈ M.toSubmodule) (hy : y ∈ M.toSubmodule) : ⁅x, y⁆ ∈ M.toSubmodule :=
  h ▸ rootSign_lie_mem b s (h ▸ hx) (h ▸ hy)
/-- The negative root Lie subalgebra `n₋` relative to `b`. -/
def negRootLieSubalgebra : LieSubalgebra K L :=
  { (negRootSubmodule b).toSubmodule with
    lie_mem' := rootSign_lie_mem_eq b false (by simp [negRootSubmodule, rootSignSub]) }
/-- The positive root Lie subalgebra `n₊` relative to `b`. -/
def posRootLieSubalgebra : LieSubalgebra K L :=
  { (posRootSubmodule b).toSubmodule with
    lie_mem' := rootSign_lie_mem_eq b true (by simp [posRootSubmodule, rootSignSub]) }
private lemma borel_lie_mem_pos {x y : L} (hx : x ∈ H.toLieSubmodule ⊔ posRootSubmodule b)
    (hy : y ∈ H.toLieSubmodule ⊔ posRootSubmodule b) : ⁅x, y⁆ ∈ posRootSubmodule b := by
  obtain ⟨h₁, hh₁, p₁, hp₁, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨h₂, hh₂, p₂, hp₂, rfl⟩ := Submodule.mem_sup.mp hy
  rw [add_lie, lie_add, lie_add, show ⁅h₁, h₂⁆ = 0 from
    congrArg Subtype.val (trivial_lie_zero H H ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩), zero_add]
  exact add_mem ((posRootSubmodule b).lie_mem (x := (⟨h₁, hh₁⟩ : H)) hp₂)
    (add_mem (lie_skew p₁ h₂ ▸ neg_mem ((posRootSubmodule b).lie_mem (x := (⟨h₂, hh₂⟩ : H)) hp₁))
      ((posRootLieSubalgebra b).lie_mem hp₁ hp₂))
/-- The Borel Lie subalgebra `b₊ = H ⊕ n₊` relative to `b`. -/
def borelSubalgebra : LieSubalgebra K L :=
  { (H.toLieSubmodule ⊔ posRootSubmodule b).toSubmodule with
    lie_mem' := fun hx hy ↦ mem_sup_right (borel_lie_mem_pos b hx hy) }
/-- Direct-sum splitting `L = n₋ ⊕ b₊`. -/
theorem isCompl_negRoot_borel :
    IsCompl (negRootLieSubalgebra b).toSubmodule (borelSubalgebra b).toSubmodule := by
  refine ⟨?_, codisj_of_sup_eq (negRootSubmodule b) (H.toLieSubmodule ⊔ posRootSubmodule b)
    (by rw [← cartan_sup_negRoot_sup_posRoot_eq_top b]; ac_rfl)⟩
  change Disjoint (negRootSubmodule b).toSubmodule
    (H.toLieSubmodule ⊔ posRootSubmodule b).toSubmodule
  let S₁ : Set (H → K) := {χ | ∃ α : H.root, ¬ b.IsPos α ∧ (α.1 : H → K) = χ}
  let S₂ : Set (H → K) := {0} ∪ {χ | ∃ α : H.root, b.IsPos α ∧ (α.1 : H → K) = χ}
  have hS : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨α, hα, h1⟩ h₂ ↦ by
    subst h1; exact h₂.elim (LieSubalgebra.isNonZero_coe_root α)
      fun ⟨β, hβ, h2⟩ ↦ hα ((Subtype.ext (Weight.ext (congrFun h2.symm)) : α = β) ▸ hβ)
  have hdisj : Disjoint (⨆ χ ∈ S₁, rootSpace H χ) (⨆ χ ∈ S₂, rootSpace H χ) :=
    (iSupIndep_genWeightSpace K H L).disjoint_biSup_biSup hS
  exact LieSubmodule.disjoint_toSubmodule.mpr (hdisj.mono
    (iSup₂_le fun α hα ↦ le_iSup₂_of_le (α.1 : H → K) ⟨α, hα, rfl⟩ le_rfl)
    (sup_le (by rw [← rootSpace_zero_eq K L H]; exact le_iSup₂_of_le 0 (Or.inl rfl) le_rfl)
      (iSup₂_le fun α hα ↦ le_iSup₂_of_le (α.1 : H → K) (Or.inr ⟨α, hα, rfl⟩) le_rfl)))
private theorem isCompl_cartan_roots :
    IsCompl H.toLieSubmodule.toSubmodule (negRootSubmodule b ⊔ posRootSubmodule b).toSubmodule :=
  ⟨LieSubmodule.disjoint_toSubmodule.mpr (by
    rw [← rootSpace_zero_eq K L H]
    refine (iSupIndep_genWeightSpace K H L (0 : H → K)).mono_right (sup_le ?_ ?_) <;>
      exact iSup₂_le fun α _ ↦ le_iSup₂_of_le (α.1 : H → K) (LieSubalgebra.isNonZero_coe_root α)
        le_rfl),
   codisj_of_sup_eq H.toLieSubmodule (negRootSubmodule b ⊔ posRootSubmodule b)
    (by rw [← cartan_sup_negRoot_sup_posRoot_eq_top b]; ac_rfl)⟩
private def toCartan : H.toLieSubmodule.toSubmodule →ₗ[K] H :=
  { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Extension of `lam : Dual K H` to a 1-dimensional character of `borelSubalgebra b`. -/
def borelChar (lam : Dual K H) : borelSubalgebra b →ₗ[K] K :=
  (lam.comp toCartan).comp ((H.toLieSubmodule.toSubmodule.projectionOnto _
    (isCompl_cartan_roots b)).comp (borelSubalgebra b).toSubmodule.subtype)
@[simp] theorem borelChar_cartan (lam : Dual K H) (h : H) :
    borelChar b lam ⟨h.1, mem_sup_left h.2⟩ = lam h :=
  congrArg (lam.comp toCartan) (projectionOnto_apply_left (isCompl_cartan_roots b) ⟨h.1, h.2⟩)
@[simp] theorem borelChar_posRoot (lam : Dual K H) {x : L} (hx : x ∈ posRootSubmodule b) :
    borelChar b lam ⟨x, mem_sup_right hx⟩ = 0 :=
  (congrArg (lam.comp toCartan) (projectionOnto_apply_right (isCompl_cartan_roots b)
    (⟨x, mem_sup_right hx⟩ : (negRootSubmodule b ⊔ posRootSubmodule b).toSubmodule))).trans
    (map_zero _)
theorem borelChar_lie (lam : Dual K H) (u v : borelSubalgebra b) : borelChar b lam ⁅u, v⁆ = 0 :=
  borelChar_posRoot b lam (borel_lie_mem_pos b u.2 v.2)
end Triangular
/-! ### 3. Universal Verma module and irreducible highest-weight quotient -/
section Verma
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] (b : (rootSystem H).Base)
open UniversalEnvelopingAlgebra (ι lift mkAlgHom)
open LieSubmodule.Quotient (mk' surjective_mk' mk_eq_zero)
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra K L
/-- Left `U(L)`-ideal defining the Verma module of highest weight `lam`. -/
def vermaLeftIdeal (lam : Dual K H) : Submodule U U :=
  Submodule.span U ({u | ∃ h : H, u = ι K (h : L) - algebraMap K U (lam h)} ∪
    {u | ∃ x ∈ posRootSubmodule b, u = ι K x})
/-- The universal Verma module `M(lam) = U(L) / I(lam)`. -/
abbrev VermaModule (lam : Dual K H) : Type (max u v) := U ⧸ vermaLeftIdeal b lam
private def vermaAction (lam : Dual K H) : L →ₗ⁅K⁆ Module.End K (VermaModule b lam) :=
  ({ toFun := fun u ↦
       { toFun := (u • ·), map_add' := smul_add u
         map_smul' := fun c m ↦ by
           dsimp; rw [← algebraMap_smul U c m, ← algebraMap_smul U c (u • m), smul_smul, smul_smul,
             Algebra.commutes] }
     map_one' := LinearMap.ext (one_smul _), map_mul' := fun u v ↦ LinearMap.ext (mul_smul u v)
     map_zero' := LinearMap.ext (zero_smul _), map_add' := fun u v ↦ LinearMap.ext (add_smul u v)
     commutes' := fun c ↦ LinearMap.ext (algebraMap_smul _ c) } :
    U →ₐ[K] Module.End K (VermaModule b lam)).toLieHom.comp (ι K)
instance (lam : Dual K H) : LieRingModule L (VermaModule b lam) :=
  LieRingModule.compLieHom _ (vermaAction b lam)
instance (lam : Dual K H) : LieModule K L (VermaModule b lam) :=
  LieModule.compLieHom _ (vermaAction b lam)
/-- Canonical cyclic highest-weight generator `1 + I(lam)` of `VermaModule b lam`. -/
def vermaGen (lam : Dual K H) : VermaModule b lam := Submodule.Quotient.mk (1 : U)
theorem vermaGen_lie_cartan (lam : Dual K H) (h : H) :
    ⁅(h : L), vermaGen b lam⁆ = lam h • vermaGen b lam := by
  rw [← sub_eq_zero, vermaGen]; change (Submodule.Quotient.mk (ι K (h : L) * 1) :
    VermaModule b lam) - lam h • Submodule.Quotient.mk 1 = 0
  rw [mul_one, ← algebraMap_smul U (lam h), ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨h, rfl⟩)
theorem vermaGen_lie_posRoot (lam : Dual K H) {x : L} (hx : x ∈ posRootSubmodule b) :
    ⁅x, vermaGen b lam⁆ = 0 := by
  change (Submodule.Quotient.mk (ι K x * 1) : VermaModule b lam) = 0
  rw [mul_one, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)
/-- `VermaModule b lam` is generated as a Lie module by `vermaGen b lam`. -/
theorem vermaModule_cyclic (lam : Dual K H) : LieSubmodule.lieSpan K L {vermaGen b lam} = ⊤ := by
  set S := LieSubmodule.lieSpan K L {vermaGen b lam}
  have hact (u : U) : ∀ w ∈ S, u • w ∈ S := by
    have hs : Function.Surjective (mkAlgHom K L) := Quot.mk_surjective; obtain ⟨t, rfl⟩ := hs u
    induction t using TensorAlgebra.induction with
    | algebraMap c => intro w hw; rw [AlgHom.commutes, algebraMap_smul]; exact S.smul_mem c hw
    | ι x => intro w hw; exact S.lie_mem (x := x) hw
    | mul _ _ ih₁ ih₂ => intro w hw; rw [map_mul, mul_smul]; exact ih₁ _ (ih₂ _ hw)
    | add _ _ ih₁ ih₂ => intro w hw; rw [map_add, add_smul]; exact add_mem (ih₁ _ hw) (ih₂ _ hw)
  refine eq_top_iff.mpr fun m _ ↦ Submodule.Quotient.induction_on _ m fun u ↦
    (show (Submodule.Quotient.mk u : VermaModule b lam) = u • vermaGen b lam by
      rw [vermaGen, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]) ▸
      hact u (vermaGen b lam) (LieSubmodule.subset_lieSpan rfl)
/-- Universal property of `VermaModule b lam`. -/
theorem vermaModule_universal_property (lam : Dual K H) {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (v : M) (hcartan : ∀ h : H, ⁅(h : L), v⁆ = lam h • v)
    (hpos : ∀ x ∈ posRootSubmodule b, ⁅x, v⁆ = 0) :
    ∃! φ : VermaModule b lam →ₗ⁅K, L⁆ M, φ (vermaGen b lam) = v := by
  let ρ := lift K (LieModule.toEnd K L M)
  let f : U →ₗ[K] M := { toFun := (ρ · v), map_add' := by simp, map_smul' := by simp }
  have hker : (vermaLeftIdeal b lam).restrictScalars K ≤ LinearMap.ker f := fun u hu ↦ by
    change ρ u v = 0; induction hu using Submodule.span_induction with
    | zero => simp | add _ _ _ _ ha hc => simp [ha, hc]
    | smul r a _ ha => change ρ (r * a) v = 0; rw [map_mul, Module.End.mul_apply, ha, map_zero]
    | mem g hg =>
      rcases hg with ⟨h, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
          toEnd_apply_apply, Module.algebraMap_end_apply, hcartan h, sub_self]
      · rw [UniversalEnvelopingAlgebra.lift_ι_apply, toEnd_apply_apply, hpos x hx]
  let φ : VermaModule b lam →ₗ⁅K, L⁆ M :=
    { Submodule.liftQ ((vermaLeftIdeal b lam).restrictScalars K) f hker with
      map_lie' := fun {x m} ↦ Submodule.Quotient.induction_on _ m fun u ↦ by
        change ρ (ι K x * u) v = ⁅x, ρ u v⁆
        rw [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
          toEnd_apply_apply] }
  refine ⟨φ, by change ρ 1 v = v; simp, fun ψ hψ ↦ LieModuleHom.ext fun m ↦ sub_eq_zero.mp ?_⟩
  have heq : (ψ - φ).ker = ⊤ := eq_top_iff.mpr <| (vermaModule_cyclic b lam) ▸
    LieSubmodule.lieSpan_le.mpr fun _ h ↦ by
      rcases h with rfl; change ψ (vermaGen b lam) - φ (vermaGen b lam) = 0
      rw [hψ, show φ (vermaGen b lam) = v by change ρ 1 v = v; simp, sub_self]
  exact show m ∈ (ψ - φ).ker by rw [heq]; trivial
/-- Unconditional non-triviality: `vermaGen b lam ≠ 0` for every weight `lam : Dual K H`. -/
theorem vermaGen_ne_zero (lam : Dual K H) : vermaGen b lam ≠ 0 := by
  let r := finrank K (negRootLieSubalgebra b); let y := Module.finBasis K (negRootLieSubalgebra b)
  let rep := polyVermaRep (isCompl_negRoot_borel b) y (borelChar b lam) (borelChar_lie b lam)
  let _ : LieRingModule L (Poly K r) := LieRingModule.compLieHom _ rep
  let _ : LieModule K L (Poly K r) := LieModule.compLieHom _ rep
  let v₀ : Poly K r := mon K 0
  have hB (w : borelSubalgebra b) : ⁅(w : L), v₀⁆ = borelChar b lam w • v₀ :=
    polyVermaRep_B_mon_zero (isCompl_negRoot_borel b) y (borelChar b lam) (borelChar_lie b lam) w
  obtain ⟨φ, hφ, -⟩ := vermaModule_universal_property b lam v₀
    (fun h ↦ by simpa [borelChar_cartan] using hB ⟨h.1, mem_sup_left h.2⟩)
    (fun x hx ↦ by simpa [borelChar_posRoot b lam hx] using hB ⟨x, mem_sup_right hx⟩)
  exact fun h0 ↦ Finsupp.single_ne_zero.mpr one_ne_zero (by rw [← hφ, h0, map_zero] : v₀ = 0)
/-- `vermaGen b lam` is a highest-weight vector of weight `lam` in `VermaModule b lam`. -/
theorem vermaGen_isHighestWeightVector (lam : Dual K H) :
    IsHighestWeightVector b (vermaGen b lam) lam :=
  ⟨vermaGen_ne_zero b lam, vermaGen_lie_cartan b lam, fun α hα _ hx ↦
    vermaGen_lie_posRoot b lam (mem_iSup_of_mem α (mem_iSup_of_mem hα hx))⟩
/-- The unique maximal proper Lie submodule of `VermaModule b lam`. -/
def vermaRad (lam : Dual K H) : LieSubmodule K L (VermaModule b lam) := sSup {P | P ≠ ⊤}
theorem vermaRad_lt_top (lam : Dual K H) : vermaRad b lam < ⊤ := by
  obtain ⟨Q, ⟨hQ_lt, hQ_max⟩, _⟩ :=
    cyclic_exists_unique_maximal_proper_submodule b (vermaGen_isHighestWeightVector b lam)
  rw [vermaModule_cyclic b lam] at hQ_lt hQ_max
  exact (sSup_le fun P hP ↦ hQ_max P (lt_top_iff_ne_top.mpr hP)).trans_lt hQ_lt
theorem le_vermaRad_of_ne_top (lam : Dual K H) {P : LieSubmodule K L (VermaModule b lam)}
    (hP : P ≠ ⊤) : P ≤ vermaRad b lam := le_sSup hP
theorem vermaRad_unique_maximal (lam : Dual K H) :
    ∃! Q : LieSubmodule K L (VermaModule b lam), Q < ⊤ ∧ ∀ P, P < ⊤ → P ≤ Q :=
  ⟨vermaRad b lam, ⟨vermaRad_lt_top b lam, fun _ hP ↦ le_sSup hP.ne⟩,
    fun _ ⟨hlt, hmax⟩ ↦ le_antisymm (le_sSup hlt.ne) (hmax _ (vermaRad_lt_top b lam))⟩
/-- The unique irreducible highest-weight quotient `L(lam) = M(lam) / vermaRad(lam)`. -/
abbrev SimpleHighestWeight (lam : Dual K H) : Type (max u v) := VermaModule b lam ⧸ vermaRad b lam
/-- Canonical highest-weight vector of `SimpleHighestWeight b lam`. -/
def simpleGen (lam : Dual K H) : SimpleHighestWeight b lam := mk' (vermaRad b lam) (vermaGen b lam)
theorem simpleGen_ne_zero (lam : Dual K H) : simpleGen b lam ≠ 0 := fun h0 ↦
  (vermaRad_lt_top b lam).not_ge <| (vermaModule_cyclic b lam) ▸ LieSubmodule.lieSpan_le.mpr
    fun _ h ↦ h ▸ (mk_eq_zero (N := vermaRad b lam)).mp h0
instance simpleHighestWeight_nontrivial (lam : Dual K H) : Nontrivial (SimpleHighestWeight b lam) :=
  ⟨⟨simpleGen b lam, 0, simpleGen_ne_zero b lam⟩⟩
/-- Irreducibility of `SimpleHighestWeight b lam` for every weight `lam : Dual K H`. -/
theorem simpleHighestWeight_isIrreducible (lam : Dual K H) :
    LieModule.IsIrreducible K L (SimpleHighestWeight b lam) :=
  LieModule.IsIrreducible.mk fun N hN ↦ by
    have htop : N.comap (mk' (vermaRad b lam)) = ⊤ := by
      by_contra hP; apply hN; refine eq_bot_iff.mpr fun y hy ↦ ?_
      obtain ⟨x, rfl⟩ := surjective_mk' (vermaRad b lam) y
      exact (mk_eq_zero (N := vermaRad b lam)).mpr (le_vermaRad_of_ne_top b lam hP hy)
    refine eq_top_iff.mpr fun y _ ↦ ?_; obtain ⟨x, rfl⟩ := surjective_mk' (vermaRad b lam) y
    exact (show x ∈ N.comap (mk' (vermaRad b lam)) by rw [htop]; trivial)
/-- `simpleGen b lam` is a highest-weight vector of weight `lam` in `SimpleHighestWeight b lam`. -/
theorem simpleGen_isHighestWeightVector (lam : Dual K H) :
    IsHighestWeightVector b (simpleGen b lam) lam :=
  ⟨simpleGen_ne_zero b lam,
   fun h ↦ by
     simpa [simpleGen, ← (mk' (vermaRad b lam)).map_lie] using
       congrArg (mk' (vermaRad b lam)) (vermaGen_lie_cartan b lam h),
   fun α hα x hx ↦ by
     simpa [simpleGen, ← (mk' (vermaRad b lam)).map_lie] using congrArg (mk' (vermaRad b lam))
       ((vermaGen_isHighestWeightVector b lam).lie_pos_root α hα x hx)⟩
/-- Every weight `lam : Dual K H` is the highest weight of an irreducible `L`-module. -/
theorem exists_irreducible_highestWeight (lam : Dual K H) :
    ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module K M) (_ : LieRingModule L M)
      (_ : LieModule K L M) (_ : LieModule.IsIrreducible K L M) (v : M),
      IsHighestWeightVector b v lam :=
  ⟨SimpleHighestWeight b lam, inferInstance, inferInstance, inferInstance, inferInstance,
    simpleHighestWeight_isIrreducible b lam, simpleGen b lam, simpleGen_isHighestWeightVector b lam⟩
end Verma
end
end EverythingIsALie.Lie.VermaModuleExistence
