/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.HoppingLoop
import EverythingIsALie.LatticeGauge.SUN.D4StrongCoupling
import EverythingIsALie.LatticeGauge.SUN.D4CoupledAreaLaw

/-!
# 4D Wilson Fermion No-Backtracking Vanishing, Simple Cycles & `SU(N)` Second Moment

1. No-backtracking & degree-1 vertex vanishing (`walkContrib_eq_zero_of_deg_one`, `quarkLoopPerturb_eq_zero_of_deg_one`).
2. Simple-cycle classification (`SimpleCycleZ4`, `walkContrib_eq_at_P`, `abs_quarkLoopLogWeight_sub_leading_le`).
3. Wilson spin corner trace `-8` (`corner_spin_trace`) and all-`N ≥ 2` `SU(N)` Haar second moment (`suNHaar_reTr_sq_ge_half`).
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.Z2D4Thermo EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. No-Backtracking & Degree-1 Vertex Vanishing -/

lemma walkSpin_eq_zero_of_adj_rev :
    ∀ {n : ℕ} (s : Fin n → DirStep) {k : ℕ} (hk : k + 1 < n), s ⟨k + 1, hk⟩ = revDir (s ⟨k, Nat.lt_of_succ_lt hk⟩) → walkSpin s = 0
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | 1, _, _, hk, _ => absurd hk (by omega)
  | n + 2, s, 0, _, hrev => by change stepSpinMat (s 0) * (stepSpinMat (s 1) * walkSpin _) = 0; rw [← Matrix.mul_assoc, show s 1 = revDir (s 0) from hrev, stepSpinMat_mul_revDir, zero_mul]
  | n + 2, s, k + 1, hk, hrev => by change stepSpinMat (s 0) * walkSpin (fun i : Fin (n + 1) => s i.succ) = 0; rw [walkSpin_eq_zero_of_adj_rev (fun i : Fin (n + 1) => s i.succ) (k := k) (Nat.lt_of_succ_lt_succ hk) hrev, mul_zero]

lemma walkSpin_trace_eq_zero_of_wrap_rev {n : ℕ} (s : Fin (n + 2) → DirStep) (hrev : s 0 = revDir (s (Fin.last (n + 1)))) : (walkSpin s).trace = 0 := by
  have hsplit : ∀ {m : ℕ} (t : Fin (m + 1) → DirStep), ∃ M : Matrix (Fin 4) (Fin 4) ℂ, walkSpin t = M * stepSpinMat (t (Fin.last m)) := by
    intro m; induction m with
    | zero => intro t; exact ⟨1, by simp [walkSpin]⟩
    | succ m ih => intro t; rcases ih (fun i : Fin (m + 1) => t i.succ) with ⟨M, hM⟩; exact ⟨stepSpinMat (t 0) * M, by change stepSpinMat (t 0) * walkSpin _ = _; rw [hM, Matrix.mul_assoc]; rfl⟩
  rcases hsplit (fun i : Fin (n + 1) => s i.succ) with ⟨M, hM⟩
  change (stepSpinMat (s 0) * walkSpin (fun i : Fin (n + 1) => s i.succ)).trace = 0
  rw [hM, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, show (Fin.last n).succ = Fin.last (n + 1) from rfl, hrev, stepSpinMat_mul_revDir, zero_mul, Matrix.trace_zero]

lemma walkPos_zero (x₀ : SiteZ4) {n : ℕ} (s : Fin n → DirStep) : walkPos x₀ s 0 = x₀ := by cases n <;> rfl

lemma walkPos_step_mem_edges (x₀ : SiteZ4) :
    ∀ {n : ℕ} (s : Fin n → DirStep) (k : Fin n), stepLinkZ4 (walkPos x₀ s k.1) (s k) ∈ walkEdges x₀ s ∧ walkPos x₀ s (k.1 + 1) = stepDirZ4 (walkPos x₀ s k.1) (s k)
  | 0, _, k => k.elim0
  | n + 1, s, k => Fin.cases ⟨Finset.mem_insert_self _ _, by simp [walkPos, walkPos_zero]⟩ (fun j =>
      let ih := walkPos_step_mem_edges (stepDirZ4 x₀ (s 0)) (fun i : Fin n => s i.succ) j; ⟨Finset.mem_insert_of_mem ih.1, ih.2⟩) k

lemma exists_step_of_mem_walkEdges (x₀ : SiteZ4) :
    ∀ {n : ℕ} (s : Fin n → DirStep) {e : LinkZ4}, e ∈ walkEdges x₀ s → ∃ k : Fin n, stepLinkZ4 (walkPos x₀ s k.1) (s k) = e
  | 0, _, _, he => by simp [walkEdges] at he
  | n + 1, s, e, he => by rw [walkEdges, Finset.mem_insert] at he; rcases he with rfl | he; exact ⟨0, rfl⟩; rcases exists_step_of_mem_walkEdges _ _ he with ⟨j, hj⟩; exact ⟨j.succ, hj⟩

private lemma stepDirZ4_ne_self (x : SiteZ4) (d : DirStep) : stepDirZ4 x d ≠ x := by
  rcases d with ⟨μ, b⟩; intro h; have hμ := congrFun h μ; cases b <;> simp [stepDirZ4, stepZ4, unstepZ4] at hμ

private lemma linkEndsZ4_stepLinkZ4_eq (x : SiteZ4) (d : DirStep) : linkEndsZ4 (stepLinkZ4 x d) = {x, stepDirZ4 x d} := by
  rcases d with ⟨μ, b⟩; cases b
  · simp [stepLinkZ4, stepDirZ4, linkEndsZ4]
  · have hs : stepZ4 (unstepZ4 x μ) μ = x := funext fun ρ => by by_cases h : ρ = μ <;> simp [stepZ4, unstepZ4, h]
    ext z; simp [stepLinkZ4, stepDirZ4, linkEndsZ4, hs, or_comm]

theorem walkContrib_eq_zero_of_deg_one {N : ℕ} (U : LinkZ4 → CompactSU N) (n : ℕ)
    {E : Finset LinkZ4} {v : SiteZ4} {e₀ : LinkZ4} (he₀ : e₀ ∈ E) (hv : v ∈ linkEndsZ4 e₀)
    (huniq : ∀ e ∈ E, v ∈ linkEndsZ4 e → e = e₀) : walkContrib U n E = 0 := by
  have hback : ∀ (x : SiteZ4) (s : Fin n → DirStep), walkEnd x s = x → walkEdges x s = E → (walkSpin s).trace = 0 := by
    intro x s hclosed hE; cases n with
    | zero => exfalso; simp [walkEdges] at hE; exact Finset.notMem_empty e₀ (hE ▸ he₀)
    | succ m =>
      cases m with
      | zero => exfalso; exact stepDirZ4_ne_self x (s 0) hclosed
      | succ m =>
        obtain ⟨k, hk⟩ := exists_step_of_mem_walkEdges x s (hE.symm ▸ he₀)
        have hstep_rev : ∀ (y : SiteZ4) (d₁ d₂ : DirStep), stepLinkZ4 y d₁ = e₀ → stepDirZ4 y d₁ = v → stepLinkZ4 v d₂ = e₀ → d₂ = revDir d₁ := by
          intro y ⟨μ₁, b₁⟩ ⟨μ₂, b₂⟩ h1 h2 h3; have h4 := stepLinkZ4_revDir y (μ₁, b₁); rw [h2, h1] at h4
          have hμ : μ₂ = μ₁ := by have := congrArg Prod.fst (h3.trans h4.symm); cases b₁ <;> cases b₂ <;> simpa [stepLinkZ4, revDir] using this
          subst hμ; cases b₁ <;> cases b₂
          · exfalso; have h0 := congrFun (congrArg Prod.snd (h3.trans h4.symm)) μ₂; simp [stepLinkZ4, revDir, unstepZ4] at h0; omega
          · rfl
          · rfl
          · exfalso; have h0 := congrFun (congrArg Prod.snd (h3.trans h4.symm)) μ₂; simp [stepLinkZ4, revDir, unstepZ4] at h0
        have harrive : ∃ j : Fin (m + 2), stepLinkZ4 (walkPos x s j.1) (s j) = e₀ ∧ walkPos x s (j.1 + 1) = v := by
          have hpos_or : walkPos x s k.1 = v ∨ stepDirZ4 (walkPos x s k.1) (s k) = v := by rw [← hk, linkEndsZ4_stepLinkZ4_eq] at hv; simpa [eq_comm] using hv
          rcases hpos_or with hv0 | hv1
          · by_cases hk0 : k.1 = 0
            · have hxv : x = v := by rw [hk0, walkPos_zero] at hv0; exact hv0
              have hm := walkPos_step_mem_edges x s (Fin.last (m + 1)); have hcl : walkPos x s ((Fin.last (m + 1)).1 + 1) = v := hclosed.trans hxv
              have hv_in := (mem_linkEndsZ4_stepLinkZ4 (walkPos x s (Fin.last (m + 1)).1) (s (Fin.last (m + 1)))).2
              rw [← hm.2, hcl] at hv_in; exact ⟨Fin.last (m + 1), huniq _ (hE ▸ hm.1) hv_in, hcl⟩
            · let j : Fin (m + 2) := ⟨k.1 - 1, by omega⟩; have hj1 : j.1 + 1 = k.1 := by dsimp [j]; omega
              have hm := walkPos_step_mem_edges x s j; have hv_in := (mem_linkEndsZ4_stepLinkZ4 (walkPos x s j.1) (s j)).2
              rw [← hm.2, hj1, hv0] at hv_in; exact ⟨j, huniq _ (hE ▸ hm.1) hv_in, by rw [hj1, hv0]⟩
          · exact ⟨k, hk, (walkPos_step_mem_edges x s k).2.trans hv1⟩
        rcases harrive with ⟨j, hj_e, hj_v⟩; by_cases hjl : j.1 + 1 < m + 2
        · let j' : Fin (m + 2) := ⟨j.1 + 1, hjl⟩
          have hj'_e : stepLinkZ4 v (s j') = e₀ := by
            have hm := hE ▸ (walkPos_step_mem_edges x s j').1; rw [show walkPos x s j'.1 = v from hj_v] at hm; exact huniq _ hm (mem_linkEndsZ4_stepLinkZ4 v (s j')).1
          rw [walkSpin_eq_zero_of_adj_rev s hjl (hstep_rev _ (s j) (s j') hj_e ((walkPos_step_mem_edges x s j).2.symm.trans hj_v) hj'_e), Matrix.trace_zero]
        · have hjlast : j = Fin.last (m + 1) := Fin.ext (by have := j.2; change j.1 = m + 1; omega)
          subst hjlast; have hx_eq : x = v := hclosed.symm.trans hj_v
          have h0_e : stepLinkZ4 v (s 0) = e₀ := by
            have hm := hE ▸ (walkPos_step_mem_edges x s 0).1; rw [Fin.val_zero, walkPos_zero, hx_eq] at hm; exact huniq _ hm (mem_linkEndsZ4_stepLinkZ4 v (s 0)).1
          exact walkSpin_trace_eq_zero_of_wrap_rev s (hstep_rev _ (s (Fin.last (m + 1))) (s 0) hj_e ((walkPos_step_mem_edges x s (Fin.last (m + 1))).2.symm.trans hj_v) h0_e)
  unfold walkContrib; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun s _ => ?_
  split_ifs with h; rw [hback x s h.1 h.2, zero_mul]; rfl

theorem quarkLoopLogWeight_eq_zero_of_deg_one (N Nf : ℕ) (κ : ℝ) {E : Finset LinkZ4} {v : SiteZ4} {e₀ : LinkZ4}
    (he₀ : e₀ ∈ E) (hv : v ∈ linkEndsZ4 e₀) (huniq : ∀ e ∈ E, v ∈ linkEndsZ4 e → e = e₀) (U : LinkZ4 → CompactSU N) :
    quarkLoopLogWeight N Nf κ E U = 0 := by unfold quarkLoopLogWeight; simp [walkContrib_eq_zero_of_deg_one U _ he₀ hv huniq]

theorem quarkLoopPerturb_eq_zero_of_deg_one (N Nf : ℕ) (κ : ℝ) {E : Finset LinkZ4} {v : SiteZ4} {e₀ : LinkZ4}
    (he₀ : e₀ ∈ E) (hv : v ∈ linkEndsZ4 e₀) (huniq : ∀ e ∈ E, v ∈ linkEndsZ4 e → e = e₀) (U : LinkZ4 → CompactSU N) :
    quarkLoopPerturb N Nf κ E U = 0 := by unfold quarkLoopPerturb; rw [quarkLoopLogWeight_eq_zero_of_deg_one N Nf κ he₀ hv huniq U]; simp

/-! ### 2. Exact Non-Backtracking Walk Classification on Simple Cycles `SimpleCycleZ4` -/

private lemma mod_bwd_add {P : ℕ} (hP : 0 < P) (a b : ℕ) : (a + (P - 1) * b + b) % P = a % P := by
  have h1 : (P - 1) * b + b = P * b := by rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ P)]
  rw [show a + (P - 1) * b + b = a + P * b by omega, Nat.add_mul_mod_self_left]

private lemma mod_eq_of_add_mod_eq {P a b c : ℕ} (ha : a < P) (hb : b < P)
    (h : (a + c) % P = (b + c) % P) : a = b := by
  have hc : c + (P - c % P) = P * (c / P + 1) := by
    have hdm := Nat.div_add_mod c P; have hlt := Nat.mod_lt c (by omega : 0 < P); rw [mul_add, mul_one]; omega
  have h0 : ∀ x < P, ((x + c) % P + (P - c % P)) % P = x := fun x hx => by
    rw [Nat.mod_add_mod, Nat.add_assoc, hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have h1 := congrArg (fun t => (t + (P - c % P)) % P) h; rwa [h0 a ha, h0 b hb] at h1

private lemma dvd_of_add_mod_eq {P a b : ℕ} (ha : a < P) (h : (a + b) % P = a) : P ∣ b := by
  rw [Nat.dvd_iff_mod_eq_zero]
  exact mod_eq_of_add_mod_eq (Nat.mod_lt b (by omega)) (by omega) (by
    rw [add_comm (b % P), Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod, h, zero_add, Nat.mod_eq_of_lt ha])

structure SimpleCycleZ4 (P : ℕ) where
  hP : 4 ≤ P
  vert : Fin P → SiteZ4
  vert_inj : Function.Injective vert
  fwdDir : Fin P → DirStep
  step_fwd : ∀ i : Fin P, stepDirZ4 (vert i) (fwdDir i) = vert ⟨(i.1 + 1) % P, Nat.mod_lt _ (by omega)⟩
  edges : Finset LinkZ4
  edges_eq : edges = Finset.univ.image (fun i : Fin P => stepLinkZ4 (vert i) (fwdDir i))
  deg_two : ∀ (i : Fin P) (d : DirStep), stepLinkZ4 (vert i) d ∈ edges →
    d = fwdDir i ∨ d = revDir (fwdDir ⟨(i.1 + (P - 1)) % P, Nat.mod_lt _ (by omega)⟩)

namespace SimpleCycleZ4
variable {P : ℕ} (C : SimpleCycleZ4 P)

def edgeAt (i : Fin P) : LinkZ4 := stepLinkZ4 (C.vert i) (C.fwdDir i)
def fwdSeq (i₀ : Fin P) : Fin P → DirStep := fun k => C.fwdDir ⟨(i₀.1 + k.1) % P, Nat.mod_lt _ (by have := C.hP; omega)⟩
def bwdSeq (i₀ : Fin P) : Fin P → DirStep := fun k =>
  revDir (C.fwdDir ⟨(i₀.1 + (P - 1) * (k.1 + 1)) % P, Nat.mod_lt _ (by have := C.hP; omega)⟩)

lemma linkVertsZ4_eq : linkVertsZ4 C.edges = Finset.univ.image C.vert := by
  ext x; simp only [linkVertsZ4, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, hxe⟩; rw [C.edges_eq, Finset.mem_image] at he; rcases he with ⟨i, _, rfl⟩
    rw [linkEndsZ4_stepLinkZ4_eq, C.step_fwd i] at hxe; simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl; exact ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨stepLinkZ4 (C.vert i) (C.fwdDir i), by rw [C.edges_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i),
      (mem_linkEndsZ4_stepLinkZ4 _ _).1⟩

lemma step_bwd (i : Fin P) :
    stepDirZ4 (C.vert i) (revDir (C.fwdDir ⟨(i.1 + (P - 1)) % P, Nat.mod_lt _ (by have := C.hP; omega)⟩)) =
      C.vert ⟨(i.1 + (P - 1)) % P, Nat.mod_lt _ (by have := C.hP; omega)⟩ := by
  have hP0 : 0 < P := by have := C.hP; omega
  let j : Fin P := ⟨(i.1 + (P - 1)) % P, Nat.mod_lt _ hP0⟩
  have hij : C.vert i = stepDirZ4 (C.vert j) (C.fwdDir j) := by
    rw [C.step_fwd j]; congr 1; exact Fin.ext (by dsimp [j]; rw [Nat.mod_add_mod, show i.1 + (P - 1) + 1 = i.1 + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  rw [hij, stepDirZ4_revDir]

private lemma track_nonbacktrack {n : ℕ} (hn : 2 ≤ n) (i₀ : Fin P) (s : Fin n → DirStep)
    (hEs : walkEdges (C.vert i₀) s ⊆ C.edges)
    (hnb : ∀ k : ℕ, ∀ hk : k + 1 < n, s ⟨k + 1, hk⟩ ≠ revDir (s ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    (∀ k ≤ n, walkPos (C.vert i₀) s k = C.vert ⟨(i₀.1 + k) % P, Nat.mod_lt _ (by have := C.hP; omega)⟩ ∧
        ∀ hk : k < n, s ⟨k, hk⟩ = C.fwdDir ⟨(i₀.1 + k) % P, Nat.mod_lt _ (by have := C.hP; omega)⟩) ∨
    (∀ k ≤ n, walkPos (C.vert i₀) s k = C.vert ⟨(i₀.1 + (P - 1) * k) % P, Nat.mod_lt _ (by have := C.hP; omega)⟩ ∧
        ∀ hk : k < n, s ⟨k, hk⟩ = revDir (C.fwdDir ⟨(i₀.1 + (P - 1) * (k + 1)) % P, Nat.mod_lt _ (by have := C.hP; omega)⟩)) := by
  have hP0 : 0 < P := by have := C.hP; omega
  have h0mem : stepLinkZ4 (C.vert i₀) (s ⟨0, by omega⟩) ∈ C.edges := by
    have hm := hEs (walkPos_step_mem_edges (C.vert i₀) s ⟨0, by omega⟩).1; rwa [walkPos_zero] at hm
  rcases C.deg_two i₀ (s ⟨0, by omega⟩) h0mem with hdir0 | hdir0
  · left; intro k; induction k with
    | zero => intro _; exact ⟨by rw [walkPos_zero]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i₀.2).symm,
        fun _ => by convert hdir0 using 2; exact Fin.ext (Nat.mod_eq_of_lt i₀.2)⟩
    | succ k ih =>
      intro hk; have ⟨hpk, hsk⟩ := ih (Nat.le_of_succ_le hk); have hklt : k < n := Nat.lt_of_succ_le hk
      have hpk1 : walkPos (C.vert i₀) s (k + 1) = C.vert ⟨(i₀.1 + (k + 1)) % P, Nat.mod_lt _ hP0⟩ := by
        rw [(walkPos_step_mem_edges _ s ⟨k, hklt⟩).2, hpk, hsk hklt, C.step_fwd]; congr 1; exact Fin.ext (by simp [Nat.mod_add_mod, add_assoc])
      refine ⟨hpk1, fun hk1 => ?_⟩
      have hmem := hEs (walkPos_step_mem_edges (C.vert i₀) s ⟨k + 1, hk1⟩).1; rw [hpk1] at hmem
      rcases C.deg_two _ _ hmem with hf | hb; exact hf
      exfalso; apply hnb k hk1; rw [hb, hsk hklt]; congr 2; exact Fin.ext (by
        dsimp; rw [Nat.mod_add_mod, show i₀.1 + (k + 1) + (P - 1) = i₀.1 + k + P by omega, Nat.add_mod_right])
  · right; intro k; induction k with
    | zero => intro _; exact ⟨by rw [walkPos_zero]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.2]),
        fun _ => by convert hdir0 using 3; exact Fin.ext (by simp)⟩
    | succ k ih =>
      intro hk; have ⟨hpk, hsk⟩ := ih (Nat.le_of_succ_le hk); have hklt : k < n := Nat.lt_of_succ_le hk
      have hmod : ∀ m : ℕ, (⟨((i₀.1 + (P - 1) * m) % P + (P - 1)) % P, Nat.mod_lt _ hP0⟩ : Fin P) =
          ⟨(i₀.1 + (P - 1) * (m + 1)) % P, Nat.mod_lt _ hP0⟩ := fun m => Fin.ext (by
        dsimp; rw [Nat.mod_add_mod, show i₀.1 + (P - 1) * m + (P - 1) = i₀.1 + (P - 1) * (m + 1) by ring])
      have hpk1 : walkPos (C.vert i₀) s (k + 1) = C.vert ⟨(i₀.1 + (P - 1) * (k + 1)) % P, Nat.mod_lt _ hP0⟩ := by
        rw [(walkPos_step_mem_edges _ s ⟨k, hklt⟩).2, hpk, hsk hklt]
        have hs := C.step_bwd ⟨(i₀.1 + (P - 1) * k) % P, Nat.mod_lt _ hP0⟩; rwa [hmod k] at hs
      refine ⟨hpk1, fun hk1 => ?_⟩
      have hmem := hEs (walkPos_step_mem_edges (C.vert i₀) s ⟨k + 1, hk1⟩).1; rw [hpk1] at hmem
      rcases C.deg_two _ _ hmem with hf | hb
      · exfalso; apply hnb k hk1; rw [hf, hsk hklt, revDir_revDir]
      · rwa [hmod (k + 1)] at hb

lemma walkContrib_eq_zero_of_not_dvd {N n : ℕ} (U : LinkZ4 → CompactSU N) (hndvd : ¬ P ∣ n) :
    walkContrib U n C.edges = 0 := by
  have hP0 : 0 < P := by have := C.hP; omega
  unfold walkContrib; rw [C.linkVertsZ4_eq, Finset.sum_image fun _ _ _ _ h => C.vert_inj h]
  refine Finset.sum_eq_zero fun i₀ _ => Finset.sum_eq_zero fun s _ => ?_
  split_ifs with h
  · rcases h with ⟨hclosed, hEs⟩; cases n with
    | zero => exact absurd (dvd_zero P) hndvd
    | succ m =>
      cases m with
      | zero => exfalso; exact stepDirZ4_ne_self _ _ hclosed
      | succ m =>
        by_cases hnb : ∃ k : ℕ, ∃ hk : k + 1 < m + 2, s ⟨k + 1, hk⟩ = revDir (s ⟨k, Nat.lt_of_succ_lt hk⟩)
        · rcases hnb with ⟨k, hk, hrev⟩; rw [walkSpin_eq_zero_of_adj_rev s hk hrev, Matrix.trace_zero, zero_mul]
        · push Not at hnb
          rcases C.track_nonbacktrack (by omega) i₀ s hEs.le hnb with hf | hb
          · exact absurd (dvd_of_add_mod_eq i₀.2 (congrArg Fin.val (C.vert_inj (hclosed.symm.trans (hf (m + 2) le_rfl).1)).symm)) hndvd
          · have hmod : (i₀.1 + (P - 1) * (m + 2)) % P = i₀.1 := congrArg Fin.val (C.vert_inj (hclosed.symm.trans (hb (m + 2) le_rfl).1)).symm
            have h1 : (i₀.1 + (m + 2)) % P = i₀.1 := calc
              (i₀.1 + (m + 2)) % P = ((i₀.1 + (P - 1) * (m + 2)) % P + (m + 2)) % P := by rw [hmod]
              _ = (i₀.1 + (P - 1) * (m + 2) + (m + 2)) % P := Nat.mod_add_mod _ _ _
              _ = i₀.1 := by rw [mod_bwd_add hP0, Nat.mod_eq_of_lt i₀.2]
            exact absurd (dvd_of_add_mod_eq i₀.2 h1) hndvd
  · rfl

/-- Every proper nonempty subset of a simple cycle has a degree-1 vertex (so its quark-loop weight vanishes). -/
lemma proper_subset_has_deg_one {E : Finset LinkZ4} (hEne : E.Nonempty) (hEsub : E ⊂ C.edges) :
    ∃ v e₀, e₀ ∈ E ∧ v ∈ linkEndsZ4 e₀ ∧ ∀ e ∈ E, v ∈ linkEndsZ4 e → e = e₀ := by
  have hP0 : 0 < P := by have := C.hP; omega
  obtain ⟨e_in, he_in⟩ := hEne; obtain ⟨e_out, he_out_C, he_out_nE⟩ := Finset.exists_of_ssubset hEsub
  rw [C.edges_eq, Finset.mem_image] at he_out_C; rcases he_out_C with ⟨i_out, _, rfl⟩
  have he_in_C := hEsub.1 he_in; rw [C.edges_eq, Finset.mem_image] at he_in_C; rcases he_in_C with ⟨i_in, _, rfl⟩
  have hex : ∃ j : Fin P, C.edgeAt j ∈ E ∧ C.edgeAt ⟨(j.1 + 1) % P, Nat.mod_lt _ hP0⟩ ∉ E := by
    by_contra hall; push Not at hall
    have hind : ∀ k : ℕ, C.edgeAt ⟨(i_in.1 + k) % P, Nat.mod_lt _ hP0⟩ ∈ E := fun k => by
      induction k with
      | zero => simpa [edgeAt, Nat.mod_eq_of_lt i_in.2] using he_in
      | succ k ih => simpa [Nat.mod_add_mod, add_assoc] using hall ⟨(i_in.1 + k) % P, Nat.mod_lt _ hP0⟩ ih
    have hmod : (i_in.1 + (i_out.1 + P - i_in.1)) % P = i_out.1 := by
      have := i_in.2; have := i_out.2
      rw [show i_in.1 + (i_out.1 + P - i_in.1) = i_out.1 + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i_out.2]
    exact he_out_nE (by simpa [edgeAt, hmod] using hind (i_out.1 + P - i_in.1))
  rcases hex with ⟨j, hj_in, hj_out⟩; let j1 : Fin P := ⟨(j.1 + 1) % P, Nat.mod_lt _ hP0⟩
  refine ⟨C.vert j1, C.edgeAt j, hj_in, by have := (mem_linkEndsZ4_stepLinkZ4 (C.vert j) (C.fwdDir j)).2; rwa [C.step_fwd j] at this, fun e he hv => ?_⟩
  have hd : ∃ d : DirStep, stepLinkZ4 (C.vert j1) d = e := by
    simp only [linkEndsZ4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h; exact ⟨(e.1, false), by simp [stepLinkZ4, h]⟩
    exact ⟨(e.1, true), Prod.ext rfl (funext fun ρ => by rw [h]; by_cases hρ : ρ = e.1 <;> simp [stepLinkZ4, stepZ4, unstepZ4, hρ])⟩
  rcases hd with ⟨d, rfl⟩; rcases C.deg_two j1 d (hEsub.1 he) with rfl | rfl
  · exact absurd he hj_out
  · have hfin : (⟨(j1.1 + (P - 1)) % P, Nat.mod_lt _ hP0⟩ : Fin P) = j := Fin.ext (by
      dsimp [j1]; rw [Nat.mod_add_mod, show j.1 + 1 + (P - 1) = j.1 + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
    rw [hfin, show C.vert j1 = stepDirZ4 (C.vert j) (C.fwdDir j) from (C.step_fwd j).symm, stepLinkZ4_revDir]; rfl

private lemma walkSpin_eq_of_fin_eq {m n : ℕ} (h : m = n) (f : Fin m → DirStep) (g : Fin n → DirStep) (hfg : ∀ k : Fin m, f k = g ⟨k.1, h ▸ k.2⟩) : walkSpin f = walkSpin g := by subst h; congr 1; funext k; exact hfg k
private lemma walkHol_eq_of_fin_eq {N m n : ℕ} (U : LinkZ4 → CompactSU N) (x : SiteZ4) (h : m = n) (f : Fin m → DirStep) (g : Fin n → DirStep) (hfg : ∀ k : Fin m, f k = g ⟨k.1, h ▸ k.2⟩) : walkHol U x f = walkHol U x g := by subst h; congr 1; funext k; exact hfg k
private lemma walkPos_eq_of_fin_eq {m n : ℕ} (x : SiteZ4) (h : m = n) (f : Fin m → DirStep) (g : Fin n → DirStep) (k : ℕ) (hfg : ∀ j : Fin m, f j = g ⟨j.1, h ▸ j.2⟩) : walkPos x f k = walkPos x g k := by subst h; congr 1; funext j; exact hfg j

lemma walkSpin_append {a b : ℕ} (s : Fin (a + b) → DirStep) :
    walkSpin s = walkSpin (fun i : Fin a => s ⟨i.1, by omega⟩) * walkSpin (fun j : Fin b => s ⟨a + j.1, by omega⟩) := by
  induction a with
  | zero => rw [walkSpin, one_mul]; exact walkSpin_eq_of_fin_eq (Nat.zero_add b) s _ fun k => by congr 1; exact Fin.ext (by simp)
  | succ a ih =>
    rw [walkSpin_eq_of_fin_eq (Nat.succ_add a b) s (fun i : Fin (a + b + 1) => s ⟨i.1, by omega⟩) (fun _ => rfl)]
    change stepSpinMat (s ⟨0, by omega⟩) * walkSpin (fun i : Fin (a + b) => s ⟨i.1 + 1, by omega⟩) =
      (stepSpinMat (s ⟨0, by omega⟩) * walkSpin (fun i : Fin a => s ⟨i.1 + 1, by omega⟩)) * walkSpin (fun j : Fin b => s ⟨a + 1 + j.1, by omega⟩)
    rw [ih (fun i : Fin (a + b) => s ⟨i.1 + 1, by omega⟩), Matrix.mul_assoc]; congr 2
    exact walkSpin_eq_of_fin_eq rfl _ _ fun j => by congr 1; exact Fin.ext (by dsimp; omega)

lemma walkHol_append {N a b : ℕ} (U : LinkZ4 → CompactSU N) (x₀ : SiteZ4) (s : Fin (a + b) → DirStep) :
    walkHol U x₀ s = walkHol U x₀ (fun i : Fin a => s ⟨i.1, by omega⟩) *
      walkHol U (walkPos x₀ s a) (fun j : Fin b => s ⟨a + j.1, by omega⟩) := by
  induction a generalizing x₀ with
  | zero => rw [walkHol, one_mul, walkPos_zero]; exact walkHol_eq_of_fin_eq U x₀ (Nat.zero_add b) s _ fun k => by congr 1; exact Fin.ext (by simp)
  | succ a ih =>
    rw [walkHol_eq_of_fin_eq U x₀ (Nat.succ_add a b) s (fun i : Fin (a + b + 1) => s ⟨i.1, by omega⟩) (fun _ => rfl),
      walkPos_eq_of_fin_eq x₀ (Nat.succ_add a b) s (fun i : Fin (a + b + 1) => s ⟨i.1, by omega⟩) (a + 1) (fun _ => rfl)]
    change stepColorMat U x₀ (s ⟨0, by omega⟩) * walkHol U (stepDirZ4 x₀ (s ⟨0, by omega⟩)) (fun i : Fin (a + b) => s ⟨i.1 + 1, by omega⟩) =
      (stepColorMat U x₀ (s ⟨0, by omega⟩) * walkHol U (stepDirZ4 x₀ (s ⟨0, by omega⟩)) (fun i : Fin a => s ⟨i.1 + 1, by omega⟩)) *
      walkHol U (walkPos (stepDirZ4 x₀ (s ⟨0, by omega⟩)) (fun i : Fin (a + b) => s ⟨i.1 + 1, by omega⟩) a) (fun j : Fin b => s ⟨a + 1 + j.1, by omega⟩)
    rw [ih (stepDirZ4 x₀ (s ⟨0, by omega⟩)) (fun i : Fin (a + b) => s ⟨i.1 + 1, by omega⟩), mul_assoc]; congr 2
    exact walkHol_eq_of_fin_eq U _ rfl _ _ fun j => by congr 1; exact Fin.ext (by dsimp; omega)

lemma walkContrib_eq_at_P {N : ℕ} (U : LinkZ4 → CompactSU N) :
    walkContrib U P C.edges = (P : ℂ) *
      ((walkSpin (C.fwdSeq ⟨0, by have := C.hP; omega⟩)).trace *
        (walkHol U (C.vert ⟨0, by have := C.hP; omega⟩) (C.fwdSeq ⟨0, by have := C.hP; omega⟩)).1.trace +
       (walkSpin (C.bwdSeq ⟨0, by have := C.hP; omega⟩)).trace *
        star (walkHol U (C.vert ⟨0, by have := C.hP; omega⟩) (C.fwdSeq ⟨0, by have := C.hP; omega⟩)).1.trace) := by
  have hP0 : 0 < P := by have := C.hP; omega
  let z0 : Fin P := ⟨0, hP0⟩
  have hfwd_pos : ∀ (i₀ : Fin P) (k : ℕ), k ≤ P → walkPos (C.vert i₀) (C.fwdSeq i₀) k = C.vert ⟨(i₀.1 + k) % P, Nat.mod_lt _ hP0⟩ := by
    intro i₀ k; induction k with
    | zero => intro _; rw [walkPos_zero]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.2])
    | succ k ih => intro hk; rw [(walkPos_step_mem_edges _ (C.fwdSeq i₀) ⟨k, by omega⟩).2, ih (by omega), fwdSeq, C.step_fwd]; congr 1; exact Fin.ext (by simp [Nat.mod_add_mod, add_assoc])
  have hbwd_pos : ∀ (i₀ : Fin P) (k : ℕ), k ≤ P → walkPos (C.vert i₀) (C.bwdSeq i₀) k = C.vert ⟨(i₀.1 + (P - 1) * k) % P, Nat.mod_lt _ hP0⟩ := by
    intro i₀ k; induction k with
    | zero => intro _; rw [walkPos_zero]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.2])
    | succ k ih =>
      intro hk; rw [(walkPos_step_mem_edges _ (C.bwdSeq i₀) ⟨k, by omega⟩).2, ih (by omega), bwdSeq]
      have hmod : (⟨((i₀.1 + (P - 1) * k) % P + (P - 1)) % P, Nat.mod_lt _ hP0⟩ : Fin P) =
          ⟨(i₀.1 + (P - 1) * (k + 1)) % P, Nat.mod_lt _ hP0⟩ := Fin.ext (by dsimp; rw [Nat.mod_add_mod, show i₀.1 + (P - 1) * k + (P - 1) = i₀.1 + (P - 1) * (k + 1) by ring])
      have hs := C.step_bwd ⟨(i₀.1 + (P - 1) * k) % P, Nat.mod_lt _ hP0⟩; rwa [hmod] at hs
  have hfwd_valid : ∀ i₀ : Fin P, walkEnd (C.vert i₀) (C.fwdSeq i₀) = C.vert i₀ ∧ walkEdges (C.vert i₀) (C.fwdSeq i₀) = C.edges := fun i₀ => by
    refine ⟨by rw [walkEnd, hfwd_pos i₀ P le_rfl]; congr 1; exact Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]), ?_⟩
    ext e; constructor
    · intro he; obtain ⟨k, rfl⟩ := exists_step_of_mem_walkEdges _ _ he
      rw [hfwd_pos i₀ k.1 k.2.le, fwdSeq, C.edges_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro he; rw [C.edges_eq, Finset.mem_image] at he; rcases he with ⟨j, _, rfl⟩
      let k : Fin P := ⟨(j.1 + P - i₀.1) % P, Nat.mod_lt _ hP0⟩
      have hmk : (⟨(i₀.1 + k.1) % P, Nat.mod_lt _ hP0⟩ : Fin P) = j := Fin.ext (by
        have := i₀.2; have := j.2; dsimp [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i₀.1 + (j.1 + P - i₀.1) = j.1 + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
      have hm := (walkPos_step_mem_edges (C.vert i₀) (C.fwdSeq i₀) k).1; rwa [hfwd_pos i₀ k.1 k.2.le, fwdSeq, hmk] at hm
  have hbwd_step_eq : ∀ (i₀ k : Fin P),
      stepLinkZ4 (C.vert ⟨(i₀.1 + (P - 1) * k.1) % P, Nat.mod_lt _ hP0⟩)
        (revDir (C.fwdDir ⟨(i₀.1 + (P - 1) * (k.1 + 1)) % P, Nat.mod_lt _ hP0⟩)) =
        C.edgeAt ⟨(i₀.1 + (P - 1) * (k.1 + 1)) % P, Nat.mod_lt _ hP0⟩ := fun i₀ k => by
    let j : Fin P := ⟨(i₀.1 + (P - 1) * (k.1 + 1)) % P, Nat.mod_lt _ hP0⟩
    have hstep : C.vert ⟨(i₀.1 + (P - 1) * k.1) % P, Nat.mod_lt _ hP0⟩ = stepDirZ4 (C.vert j) (C.fwdDir j) := by
      rw [C.step_fwd j]; congr 1; exact Fin.ext (by
        dsimp [j]; rw [Nat.mod_add_mod, show i₀.1 + (P - 1) * (k.1 + 1) + 1 = i₀.1 + (P - 1) * k.1 + P by
          have := C.hP; zify [show 1 ≤ P by omega]; ring, Nat.add_mod_right])
    rw [hstep, stepLinkZ4_revDir]; rfl
  have hbwd_valid : ∀ i₀ : Fin P, walkEnd (C.vert i₀) (C.bwdSeq i₀) = C.vert i₀ ∧ walkEdges (C.vert i₀) (C.bwdSeq i₀) = C.edges := fun i₀ => by
    refine ⟨by rw [walkEnd, hbwd_pos i₀ P le_rfl]; congr 1; exact Fin.ext (by dsimp; rw [mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₀.2]), ?_⟩
    ext e; constructor
    · intro he; obtain ⟨k, rfl⟩ := exists_step_of_mem_walkEdges _ _ he
      rw [hbwd_pos i₀ k.1 k.2.le, bwdSeq, hbwd_step_eq i₀ k, edgeAt, C.edges_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro he; rw [C.edges_eq, Finset.mem_image] at he; rcases he with ⟨j, _, rfl⟩
      let k : Fin P := ⟨(i₀.1 + P - j.1 - 1) % P, Nat.mod_lt _ hP0⟩
      have hm := (walkPos_step_mem_edges (C.vert i₀) (C.bwdSeq i₀) k).1; rw [hbwd_pos i₀ k.1 k.2.le, bwdSeq, hbwd_step_eq i₀ k] at hm
      have hmk : (⟨(i₀.1 + (P - 1) * (k.1 + 1)) % P, Nat.mod_lt _ hP0⟩ : Fin P) = j := Fin.ext (by
        have hi := i₀.2; have hj := j.2; dsimp
        have hk1 : (k.1 + 1) % P = (i₀.1 + P - j.1) % P := by dsimp [k]; rw [Nat.mod_add_mod, show i₀.1 + P - j.1 - 1 + 1 = i₀.1 + P - j.1 by omega]
        rw [Nat.add_mod, Nat.mul_mod, hk1, ← Nat.mul_mod, ← Nat.add_mod]
        exact mod_eq_of_add_mod_eq (Nat.mod_lt _ hP0) hj (by rw [Nat.mod_add_mod, mod_bwd_add hP0, show j.1 + (i₀.1 + P - j.1) = i₀.1 + P by omega, Nat.add_mod_right]))
      rwa [hmk] at hm
  have hne_fb : ∀ i₀ : Fin P, C.fwdSeq i₀ ≠ C.bwdSeq i₀ := fun i₀ hEq => by
    have hs := congrArg (stepDirZ4 (C.vert i₀)) (congrFun hEq z0); simp only [fwdSeq, bwdSeq, z0, add_zero] at hs
    have h0 : (⟨i₀.1 % P, Nat.mod_lt _ hP0⟩ : Fin P) = i₀ := Fin.ext (Nat.mod_eq_of_lt i₀.2)
    have h1 : (⟨(i₀.1 + (P - 1) * (0 + 1)) % P, Nat.mod_lt _ hP0⟩ : Fin P) = ⟨(i₀.1 + (P - 1)) % P, Nat.mod_lt _ hP0⟩ := Fin.ext (by simp)
    rw [h0, h1, C.step_fwd, C.step_bwd] at hs
    have hval : (i₀.1 + 1) % P = (i₀.1 + (P - 1)) % P := congrArg Fin.val (C.vert_inj hs)
    have h2 : (i₀.1 + 2) % P = i₀.1 := calc
      (i₀.1 + 2) % P = ((i₀.1 + 1) % P + 1) % P := by rw [Nat.mod_add_mod]
      _ = ((i₀.1 + (P - 1)) % P + 1) % P := by rw [hval]
      _ = (i₀.1 + P) % P := by rw [Nat.mod_add_mod, show i₀.1 + (P - 1) + 1 = i₀.1 + P by omega]
      _ = i₀.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
    have hdvd := Nat.le_of_dvd (by decide) (dvd_of_add_mod_eq i₀.2 h2); have := C.hP; omega
  have hcyc_spin : ∀ (s : Fin P → DirStep) (i₀ : Fin P),
      (walkSpin (fun k : Fin P => s ⟨(i₀.1 + k.1) % P, Nat.mod_lt _ hP0⟩)).trace = (walkSpin s).trace := fun s i₀ => by
    have h1 := walkSpin_append (a := P - i₀.1) (b := i₀.1) (fun k : Fin ((P - i₀.1) + i₀.1) => s ⟨(i₀.1 + k.1) % P, Nat.mod_lt _ hP0⟩)
    have h2 := walkSpin_append (a := i₀.1) (b := P - i₀.1) (fun k : Fin (i₀.1 + (P - i₀.1)) => s ⟨k.1, by omega⟩)
    have hEq1 : walkSpin (fun k : Fin P => s ⟨(i₀.1 + k.1) % P, Nat.mod_lt _ hP0⟩) =
        walkSpin (fun i : Fin (P - i₀.1) => s ⟨i₀.1 + i.1, by omega⟩) * walkSpin (fun j : Fin i₀.1 => s ⟨j.1, by omega⟩) := by
      rw [walkSpin_eq_of_fin_eq (by have := i₀.2; omega : P = (P - i₀.1) + i₀.1)
        (fun k : Fin P => s ⟨(i₀.1 + k.1) % P, Nat.mod_lt _ hP0⟩)
        (fun k : Fin ((P - i₀.1) + i₀.1) => s ⟨(i₀.1 + k.1) % P, Nat.mod_lt _ hP0⟩) (fun _ => rfl), h1]; congr 1
      · exact walkSpin_eq_of_fin_eq rfl _ _ fun i => by congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by have := i.2; omega))
      · exact walkSpin_eq_of_fin_eq rfl _ _ fun j => by congr 1; exact Fin.ext (by
          dsimp; have := i₀.2; have := j.2; rw [show i₀.1 + (P - i₀.1 + j.1) = j.1 + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have hEq2 : walkSpin s = walkSpin (fun j : Fin i₀.1 => s ⟨j.1, by omega⟩) * walkSpin (fun i : Fin (P - i₀.1) => s ⟨i₀.1 + i.1, by omega⟩) := by
      rw [walkSpin_eq_of_fin_eq (by have := i₀.2; omega : P = i₀.1 + (P - i₀.1)) s (fun k : Fin (i₀.1 + (P - i₀.1)) => s ⟨k.1, by omega⟩) (fun _ => rfl), h2]
    rw [hEq1, hEq2, Matrix.trace_mul_comm]
  have hcyc_hol : ∀ i₀ : Fin P, (walkHol U (C.vert i₀) (C.fwdSeq i₀)).1.trace = (walkHol U (C.vert z0) (C.fwdSeq z0)).1.trace := fun i₀ => by
    have h1 := walkHol_append U (C.vert i₀) (a := P - i₀.1) (b := i₀.1) (fun k => C.fwdSeq i₀ ⟨k.1, by omega⟩)
    have h2 := walkHol_append U (C.vert z0) (a := i₀.1) (b := P - i₀.1) (fun k => C.fwdSeq z0 ⟨k.1, by omega⟩)
    have hP1 : walkPos (C.vert i₀) (fun k : Fin ((P - i₀.1) + i₀.1) => C.fwdSeq i₀ ⟨k.1, by omega⟩) (P - i₀.1) = C.vert z0 := by
      rw [walkPos_eq_of_fin_eq (C.vert i₀) (by have := i₀.2; omega) _ (C.fwdSeq i₀) (P - i₀.1) (fun _ => rfl),
        hfwd_pos i₀ (P - i₀.1) (by omega)]; congr 1; exact Fin.ext (by simp [z0, show i₀.1 + (P - i₀.1) = P by have := i₀.2; omega])
    have hP2 : walkPos (C.vert z0) (fun k : Fin (i₀.1 + (P - i₀.1)) => C.fwdSeq z0 ⟨k.1, by omega⟩) i₀.1 = C.vert i₀ := by
      rw [walkPos_eq_of_fin_eq (C.vert z0) (by have := i₀.2; omega) _ (C.fwdSeq z0) i₀.1 (fun _ => rfl),
        hfwd_pos z0 i₀.1 i₀.2.le]; congr 1; exact Fin.ext (by simp [z0, Nat.mod_eq_of_lt i₀.2])
    have hf1 : walkHol U (C.vert i₀) (C.fwdSeq i₀) =
        walkHol U (C.vert i₀) (fun j : Fin (P - i₀.1) => C.fwdDir ⟨i₀.1 + j.1, by omega⟩) * walkHol U (C.vert z0) (fun j : Fin i₀.1 => C.fwdDir ⟨j.1, by omega⟩) := by
      rw [walkHol_eq_of_fin_eq U (C.vert i₀) (by have := i₀.2; omega : P = (P - i₀.1) + i₀.1)
        (C.fwdSeq i₀) (fun k : Fin ((P - i₀.1) + i₀.1) => C.fwdSeq i₀ ⟨k.1, by omega⟩) (fun _ => rfl), h1, hP1]; congr 1
      · exact walkHol_eq_of_fin_eq U _ rfl _ _ fun j => by simp only [fwdSeq]; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by have := j.2; omega))
      · exact walkHol_eq_of_fin_eq U _ rfl _ _ fun j => by simp only [fwdSeq]; congr 1; exact Fin.ext (by
          dsimp; have := i₀.2; have := j.2; rw [show i₀.1 + (P - i₀.1 + j.1) = j.1 + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have hf2 : walkHol U (C.vert z0) (C.fwdSeq z0) =
        walkHol U (C.vert z0) (fun j : Fin i₀.1 => C.fwdDir ⟨j.1, by omega⟩) * walkHol U (C.vert i₀) (fun j : Fin (P - i₀.1) => C.fwdDir ⟨i₀.1 + j.1, by omega⟩) := by
      rw [walkHol_eq_of_fin_eq U (C.vert z0) (by have := i₀.2; omega : P = i₀.1 + (P - i₀.1))
        (C.fwdSeq z0) (fun k : Fin (i₀.1 + (P - i₀.1)) => C.fwdSeq z0 ⟨k.1, by omega⟩) (fun _ => rfl), h2, hP2]; congr 1
      · exact walkHol_eq_of_fin_eq U _ rfl _ _ fun j => by simp only [fwdSeq, z0, zero_add]; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by have := j.2; omega))
      · exact walkHol_eq_of_fin_eq U _ rfl _ _ fun j => by simp only [fwdSeq, z0, zero_add]; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by have := j.2; omega))
    rw [hf1, hf2, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm]
  have hbwd_hol : ∀ i₀ : Fin P, (walkHol U (C.vert i₀) (C.bwdSeq i₀)).1.trace = star (walkHol U (C.vert z0) (C.fwdSeq z0)).1.trace := fun i₀ => by
    have hinv : ∀ {m : ℕ} (x : SiteZ4) (s : Fin m → DirStep),
        walkHol U (walkPos x s m) (fun k : Fin m => revDir (s ⟨m - 1 - k.1, by omega⟩)) = (walkHol U x s)⁻¹ := by
      intro m; induction m with
      | zero => intros; simp [walkHol]
      | succ m ih =>
        intro x s
        have hstep1 : walkPos x s (m + 1) = stepDirZ4 (walkPos x s m) (s (Fin.last m)) := (walkPos_step_mem_edges x s (Fin.last m)).2
        have hrec : walkHol U x s = walkHol U x (fun i : Fin m => s ⟨i.1, by omega⟩) * stepColorMat U (walkPos x s m) (s (Fin.last m)) := by
          simpa [walkHol, Fin.last] using walkHol_append U x (a := m) (b := 1) s
        have hrev_step : stepColorMat U (stepDirZ4 (walkPos x s m) (s (Fin.last m))) (revDir (s (Fin.last m))) =
            (stepColorMat U (walkPos x s m) (s (Fin.last m)))⁻¹ := by
          rcases hd : s (Fin.last m) with ⟨μ, b⟩
          have hlink := stepLinkZ4_revDir (walkPos x s m) (μ, b)
          cases b <;> simp [stepColorMat, revDir] at hlink ⊢ <;> rw [hlink]
        change stepColorMat U (walkPos x s (m + 1)) (revDir (s ⟨m, by omega⟩)) * walkHol U (stepDirZ4 (walkPos x s (m + 1)) (revDir (s ⟨m, by omega⟩))) _ = _
        rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, hstep1, hrev_step, stepDirZ4_revDir, hrec, mul_inv_rev]; congr 1
        have hpos_eq : ∀ {k : ℕ}, k ≤ m → walkPos x s k = walkPos x (fun i : Fin m => s ⟨i.1, by omega⟩) k := by
          intro k; induction k with
          | zero => intros; rw [walkPos_zero, walkPos_zero]
          | succ k ihk => intro hk; rw [(walkPos_step_mem_edges x s ⟨k, by omega⟩).2, (walkPos_step_mem_edges x (fun i : Fin m => s ⟨i.1, by omega⟩) ⟨k, by omega⟩).2, ihk (by omega)]
        rw [hpos_eq le_rfl, ← ih x (fun i : Fin m => s ⟨i.1, by omega⟩)]
        exact walkHol_eq_of_fin_eq U _ rfl _ _ fun k => by dsimp only; congr 2; exact Fin.ext (by dsimp; omega)
    have hbwd_eq : walkHol U (C.vert i₀) (C.bwdSeq i₀) = (walkHol U (C.vert i₀) (C.fwdSeq i₀))⁻¹ := by
      have h := hinv (C.vert i₀) (C.fwdSeq i₀); rw [show walkPos (C.vert i₀) (C.fwdSeq i₀) P = C.vert i₀ from (hfwd_valid i₀).1] at h
      rw [← h]; exact walkHol_eq_of_fin_eq U _ rfl _ _ fun k => by
        simp only [bwdSeq, fwdSeq]; congr 2; apply Fin.ext; dsimp; have hk := k.2
        exact mod_eq_of_add_mod_eq (Nat.mod_lt _ hP0) (Nat.mod_lt _ hP0) (c := k.1 + 1) (by
          rw [Nat.mod_add_mod, Nat.mod_add_mod, mod_bwd_add hP0, show i₀.1 + (P - 1 - k.1) + (k.1 + 1) = i₀.1 + P by omega, Nat.add_mod_right])
    rw [hbwd_eq, show ((walkHol U (C.vert i₀) (C.fwdSeq i₀))⁻¹).1.trace = star (walkHol U (C.vert i₀) (C.fwdSeq i₀)).1.trace by
      change (star (walkHol U (C.vert i₀) (C.fwdSeq i₀)).1).trace = _; simp [Matrix.trace, Matrix.star_apply], hcyc_hol i₀]
  have hbwd_spin : ∀ i₀ : Fin P, (walkSpin (C.bwdSeq i₀)).trace = (walkSpin (C.bwdSeq z0)).trace := fun i₀ => by
    let rot : Fin P := ⟨(P - i₀.1) % P, Nat.mod_lt _ hP0⟩; have h := hcyc_spin (C.bwdSeq z0) rot
    have hEq : (fun k : Fin P => C.bwdSeq z0 ⟨(rot.1 + k.1) % P, Nat.mod_lt _ hP0⟩) = C.bwdSeq i₀ := by
      funext k; simp only [bwdSeq, z0, zero_add]; congr 2; apply Fin.ext; dsimp; have hi := i₀.2; have hk := k.2
      rw [show ((P - 1) * ((rot.1 + k.1) % P + 1)) % P = ((P - 1) * (P - i₀.1 + k.1 + 1)) % P by
        rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show rot.1 = (P - i₀.1) % P from rfl,
          Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod, Nat.add_assoc]]
      exact mod_eq_of_add_mod_eq (Nat.mod_lt _ hP0) (Nat.mod_lt _ hP0) (c := P - i₀.1 + k.1 + 1) (by
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
          show (P - 1) * (P - i₀.1 + k.1 + 1) + (P - i₀.1 + k.1 + 1) = 0 + (P - 1) * (P - i₀.1 + k.1 + 1) + (P - i₀.1 + k.1 + 1) by ring,
          mod_bwd_add hP0, show i₀.1 + (P - 1) * (k.1 + 1) + (P - i₀.1 + k.1 + 1) = P + (P - 1) * (k.1 + 1) + (k.1 + 1) by omega,
          mod_bwd_add hP0, Nat.mod_self, Nat.zero_mod])
    rwa [hEq] at h
  unfold walkContrib; rw [C.linkVertsZ4_eq, Finset.sum_image fun _ _ _ _ h => C.vert_inj h]
  have hrow : ∀ i₀ : Fin P,
      (∑ s : Fin P → DirStep, if walkEnd (C.vert i₀) s = C.vert i₀ ∧ walkEdges (C.vert i₀) s = C.edges then
        (walkSpin s).trace * (walkHol U (C.vert i₀) s).1.trace else 0) =
      (walkSpin (C.fwdSeq z0)).trace * (walkHol U (C.vert z0) (C.fwdSeq z0)).1.trace +
      (walkSpin (C.bwdSeq z0)).trace * star (walkHol U (C.vert z0) (C.fwdSeq z0)).1.trace := fun i₀ => by
    rw [← Finset.sum_subset (Finset.subset_univ ({C.fwdSeq i₀, C.bwdSeq i₀} : Finset (Fin P → DirStep))) fun s _ hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; split_ifs with h
      · by_cases hnb : ∃ k : ℕ, ∃ hk : k + 1 < P, s ⟨k + 1, hk⟩ = revDir (s ⟨k, Nat.lt_of_succ_lt hk⟩)
        · rcases hnb with ⟨k, hk, hrev⟩; rw [walkSpin_eq_zero_of_adj_rev s hk hrev, Matrix.trace_zero, zero_mul]
        · push Not at hnb; rcases C.track_nonbacktrack (by have := C.hP; omega) i₀ s h.2.le hnb with hf | hb
          · exact absurd (funext fun k : Fin P => (hf k.1 k.2.le).2 k.2) hs.1
          · exact absurd (funext fun k : Fin P => (hb k.1 k.2.le).2 k.2) hs.2
      · rfl]
    rw [Finset.sum_pair (hne_fb i₀), if_pos (hfwd_valid i₀), if_pos (hbwd_valid i₀), hcyc_hol i₀, hbwd_hol i₀, hbwd_spin i₀]
    congr 1; congr 1
    have hf := hcyc_spin (C.fwdSeq z0) i₀
    have hfeq : (fun k : Fin P => C.fwdSeq z0 ⟨(i₀.1 + k.1) % P, Nat.mod_lt _ hP0⟩) = C.fwdSeq i₀ := by
      funext k; simp only [fwdSeq, z0, zero_add]; congr 1; exact Fin.ext (Nat.mod_mod _ _)
    rwa [hfeq] at hf
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

/-- Leading term + `O((16 |κ|)^(2P))` tail for `quarkLoopLogWeight` on a simple cycle `C`. -/
theorem abs_quarkLoopLogWeight_sub_leading_le {N Nf : ℕ} {κ : ℝ} (hκ : |κ| ≤ 1 / 32)
    (U : LinkZ4 → CompactSU N) :
    |quarkLoopLogWeight N Nf κ C.edges U - (-(Nf : ℝ) * (κ ^ P / (P : ℝ)) * (walkContrib U P C.edges).re)| ≤
      16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ (2 * P) := by
  have hP0 : 0 < P := by have := C.hP; omega
  have h16_lt : 16 * |κ| < 1 := by linarith
  let f : ℕ → ℝ := fun n => (κ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (walkContrib U (n + 1) C.edges).re
  have hf : Summable f := summable_walkContrib_term hκ C.edges U
  rw [quarkLoopLogWeight, ← hf.sum_add_tsum_nat_add (2 * P - 1)]
  have hsum_eq : ∑ n ∈ Finset.range (2 * P - 1), f n = f (P - 1) := by
    rw [Finset.sum_eq_single (P - 1)]
    · intro n hn hne; have hlt : n < 2 * P - 1 := Finset.mem_range.mp hn
      have hndvd : ¬ P ∣ (n + 1) := by
        rintro ⟨q, hq⟩; rcases eq_or_ne q 0 with rfl | hq0; omega; rcases eq_or_ne q 1 with rfl | hq1; omega
        have h2 : 2 * P ≤ P * q := by rw [mul_comm P q]; exact Nat.mul_le_mul_right P (by omega)
        omega
      simp [f, C.walkContrib_eq_zero_of_not_dvd U hndvd]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  have hlead : -(Nf : ℝ) * f (P - 1) = -(Nf : ℝ) * (κ ^ P / (P : ℝ)) * (walkContrib U P C.edges).re := by
    simp only [f, show P - 1 + 1 = P by omega]; ring
  rw [hsum_eq, mul_add, hlead, add_sub_cancel_left, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg Nf)]
  have htail_summ : Summable (fun k : ℕ => 8 * (N : ℝ) * (16 * |κ|) ^ (2 * P + k)) :=
    (((summable_geometric_of_lt_one (r := 16 * |κ|) (by positivity) h16_lt).mul_left ((16 * |κ|) ^ (2 * P))).mul_left (8 * (N : ℝ))).congr fun k => by rw [pow_add]
  have hnorm_le : ∀ k : ℕ, ‖f (k + (2 * P - 1))‖ ≤ 8 * (N : ℝ) * (16 * |κ|) ^ (2 * P + k) := fun k => by
    have hkn : k + (2 * P - 1) + 1 = 2 * P + k := by omega
    have h := walkContrib_term_norm_le κ C.edges U (k + (2 * P - 1)); rw [hkn] at h; simpa only [f, hkn] using h
  have htsum_le : |∑' k : ℕ, f (k + (2 * P - 1))| ≤ 16 * (N : ℝ) * (16 * |κ|) ^ (2 * P) := by
    have h1 := (norm_tsum_le_tsum_norm (hf.comp_injective (add_left_injective (2 * P - 1))).norm).trans
      (Summable.tsum_le_tsum hnorm_le (hf.comp_injective (add_left_injective (2 * P - 1))).norm htail_summ)
    have hfac : ∑' k : ℕ, 8 * (N : ℝ) * (16 * |κ|) ^ (2 * P + k) = 8 * (N : ℝ) * (16 * |κ|) ^ (2 * P) * ∑' k : ℕ, (16 * |κ|) ^ k := by
      rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_add]; ring
    rw [Real.norm_eq_abs] at h1; rw [hfac, tsum_geometric_of_lt_one (by positivity) h16_lt] at h1
    have hinv : (1 - 16 * |κ|)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    exact h1.trans (by calc 8 * (N : ℝ) * (16 * |κ|) ^ (2 * P) * (1 - 16 * |κ|)⁻¹ ≤ 8 * (N : ℝ) * (16 * |κ|) ^ (2 * P) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 16 * (N : ℝ) * (16 * |κ|) ^ (2 * P) := by ring)
  calc (Nf : ℝ) * |∑' k : ℕ, f (k + (2 * P - 1))| ≤ (Nf : ℝ) * (16 * (N : ℝ) * (16 * |κ|) ^ (2 * P)) := mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg _)
    _ = 16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ (2 * P) := by ring

end SimpleCycleZ4

/-! ### 3. Wilson Spin Corner Traces & All-`N ≥ 2` `SU(N)` Haar Second Moment -/

lemma stepSpinMat_pow_dir (μ : Fin 4) (b : Bool) : ∀ k : ℕ, stepSpinMat (μ, b) ^ (k + 1) = ((2 : ℂ) ^ k) • stepSpinMat (μ, b)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, stepSpinMat_pow_dir μ b k, Matrix.smul_mul]
    have hsq : stepSpinMat (μ, b) * stepSpinMat (μ, b) = (2 : ℂ) • stepSpinMat (μ, b) := by
      cases b
      · change (1 - γE μ) * (1 - γE μ) = (2 : ℂ) • (1 - γE μ); rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, γE_sq]; ext i j; simp; ring
      · change (1 + γE μ) * (1 + γE μ) = (2 : ℂ) • (1 + γE μ); rw [add_mul, mul_add, mul_add, one_mul, mul_one, γE_sq]; ext i j; simp; ring
    rw [hsq, smul_smul, pow_succ]

lemma corner_spin_trace {μ ν : Fin 4} (hμν : μ ≠ ν) : (stepSpinMat (μ, false) * stepSpinMat (ν, false) * stepSpinMat (μ, true) * stepSpinMat (ν, true)).trace = -8 := by
  have hanti : γE ν * γE μ = -(γE μ * γE ν) := eq_neg_of_add_eq_zero_right (by simpa [hμν] using γE_clifford μ ν)
  have h1 : (1 - γE μ) * (1 - γE ν) * (1 + γE μ) * (1 + γE ν) = (-2 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ + γE ν - γE μ * γE ν) := by
    have ha : (1 - γE μ) * (1 + γE μ) = 0 := by rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, γE_sq, add_comm (1 : Matrix (Fin 4) (Fin 4) ℂ) (γE μ), sub_self]
    have hb : (1 - γE μ) * (1 - γE ν) * (1 + γE μ) = (-2 : ℂ) • ((1 - γE μ) * γE ν) := by
      have hcomm : γE ν * (1 + γE μ) = (1 - γE μ) * γE ν := by rw [mul_add, sub_mul, mul_one, one_mul, hanti]; abel
      have hsq : (1 - γE μ) * (1 - γE μ) = (2 : ℂ) • (1 - γE μ) := by rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, γE_sq]; ext i j; simp; ring
      calc (1 - γE μ) * (1 - γE ν) * (1 + γE μ) = (1 - γE μ) * (1 + γE μ) - (1 - γE μ) * (γE ν * (1 + γE μ)) := by noncomm_ring
        _ = -((1 - γE μ) * (1 - γE μ) * γE ν) := by rw [ha, zero_sub, hcomm, Matrix.mul_assoc]
        _ = (-2 : ℂ) • ((1 - γE μ) * γE ν) := by rw [hsq, Matrix.smul_mul, ← neg_smul]
    have hc : γE ν * (1 + γE ν) = 1 + γE ν := by rw [mul_add, mul_one, γE_sq]; abel
    rw [hb, Matrix.smul_mul, Matrix.mul_assoc, hc]; congr 1; noncomm_ring
  have htr_prod : (γE μ * γE ν).trace = 0 := by
    have h := congrArg Matrix.trace hanti; rw [Matrix.trace_mul_comm, Matrix.trace_neg] at h
    exact (mul_eq_zero.mp (show (2 : ℂ) * (γE μ * γE ν).trace = 0 by linear_combination h)).resolve_left (by norm_num)
  have htr_γ : ∀ ρ : Fin 4, (γE ρ).trace = 0 := fun ρ => by fin_cases ρ <;> simp [γE, Matrix.trace, Fin.sum_univ_four]
  change ((1 - γE μ) * (1 - γE ν) * (1 + γE μ) * (1 + γE ν)).trace = -8
  rw [h1, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_γ μ, htr_γ ν, htr_prod]; norm_num

lemma rect_corner_spin_trace : (stepSpinMat (0, false) * stepSpinMat (3, false) * stepSpinMat (0, true) * stepSpinMat (3, true)).trace = -8 := corner_spin_trace (by decide)
lemma rect_corner_spin_trace_rev : (stepSpinMat (3, false) * stepSpinMat (0, false) * stepSpinMat (3, true) * stepSpinMat (0, true)).trace = -8 := corner_spin_trace (by decide)

/-- **All-`N ≥ 2` `SU(N)` Haar Second Moment:** `1 / 2 ≤ ∫ u : CompactSU N, (suNReTr N u) ^ 2`. -/
theorem suNHaar_reTr_sq_ge_half {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) ≤ ∫ u : CompactSU N, (suNReTr N u) ^ 2 ∂(suNHaarMeasure N) := by
  have hnorm : ∫ u : CompactSU N, ‖u.1.trace‖ ^ 2 ∂(suNHaarMeasure N) = 1 := suNHaar_norm_trace_sq (by omega : 0 < N)
  have hcont : Continuous (fun u : CompactSU N => u.1.trace) := continuous_suN_trace N
  have hIntRe : Integrable (fun u : CompactSU N => (suNReTr N u) ^ 2) (suNHaarMeasure N) :=
    ((Complex.continuous_re.comp hcont).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntIm : Integrable (fun u : CompactSU N => (u.1.trace.im) ^ 2) (suNHaarMeasure N) :=
    ((Complex.continuous_im.comp hcont).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ u : CompactSU N, (suNReTr N u) ^ 2 ∂(suNHaarMeasure N)) + (∫ u : CompactSU N, (u.1.trace.im) ^ 2 ∂(suNHaarMeasure N)) = 1 := by
    rw [← integral_add hIntRe hIntIm, ← hnorm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change (u.1.trace.re) ^ 2 + (u.1.trace.im) ^ 2 = ‖u.1.trace‖ ^ 2; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have him0 : ∀ u : CompactSU 2, u.1.trace.im = 0 := fun u => by rw [← e4ToMat2_mat2ToE4_su2 u]; simp [Matrix.trace, Fin.sum_univ_two, e4ToMat2]
    have h0 : ∫ u : CompactSU 2, (u.1.trace.im) ^ 2 ∂(suNHaarMeasure 2) = 0 := by simp [him0]
    linarith
  · have hζ2_ne : (suNCenterPhase N) ^ 2 ≠ 1 := by
      rw [suNCenterPhase, ← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]; rintro ⟨k, hk⟩
      have hdiv : (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hdiv] at hk; have hre : 2 * (2 * Real.pi / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.im hk
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos; have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hk_eq : (2 : ℝ) / (N : ℝ) = (k : ℝ) := by field_simp [hNne] at hre; exact (div_eq_iff hNne).mpr (by linarith)
      have hkpos : (0 : ℤ) < k := Int.cast_pos.mp (by rw [← hk_eq]; positivity)
      have hklt : k < 1 := Int.cast_lt.mp (by rw [← hk_eq]; push_cast; rw [div_lt_one (by exact_mod_cast (by omega : 0 < N))]; exact_mod_cast hN3)
      omega
    have hshift : ∫ u : CompactSU N, (u.1.trace) ^ 2 ∂(suNHaarMeasure N) = (suNCenterPhase N) ^ 2 * ∫ u : CompactSU N, (u.1.trace) ^ 2 ∂(suNHaarMeasure N) := by
      conv_lhs => rw [← integral_mul_left_eq_self (μ := suNHaarMeasure N) (fun u : CompactSU N => (u.1.trace) ^ 2) (suNCenterGen N hN)]
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [trace_suNCenterGen_mul hN, mul_pow])
    have hzero : ∫ u : CompactSU N, (u.1.trace) ^ 2 ∂(suNHaarMeasure N) = 0 :=
      (mul_eq_zero.mp (show (1 - (suNCenterPhase N) ^ 2) * _ = 0 by linear_combination hshift)).resolve_left (sub_ne_zero.mpr hζ2_ne.symm)
    have hre_int := Complex.reCLM.integral_comp_comm ((hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := suNHaarMeasure N))
    change ∫ u : CompactSU N, ((u.1.trace) ^ 2).re ∂(suNHaarMeasure N) = (∫ u : CompactSU N, (u.1.trace) ^ 2 ∂(suNHaarMeasure N)).re at hre_int
    have hdiff : (∫ u : CompactSU N, (suNReTr N u) ^ 2 ∂(suNHaarMeasure N)) - (∫ u : CompactSU N, (u.1.trace.im) ^ 2 ∂(suNHaarMeasure N)) = 0 := by
      rw [← integral_sub hIntRe hIntIm, show (0 : ℝ) = (∫ u : CompactSU N, (u.1.trace) ^ 2 ∂(suNHaarMeasure N)).re by rw [hzero]; rfl, ← hre_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u => by change (u.1.trace.re) ^ 2 - (u.1.trace.im) ^ 2 = ((u.1.trace) ^ 2).re; simp [sq, Complex.mul_re])
    linarith

end

end EverythingIsALie.LatticeGauge.WilsonFermions4D
