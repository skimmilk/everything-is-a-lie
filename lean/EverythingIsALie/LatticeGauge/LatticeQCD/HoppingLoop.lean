/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.MatrixLogDet
import EverythingIsALie.LatticeGauge.SUN.D4BulkPolymer

/-!
# 4D Wilson Fermion Closed-Walk Hopping Expansion & Mayer Factorization on `ℤ⁴`

Decomposes `Tr(H_W(U)^(n+1))` into closed lattice walks on `ℤ⁴`, defines box-independent,
`ℤ⁴`-translation-invariant quark-loop weights `quarkLoopLogWeight` and Mayer factors
`quarkLoopPerturb`, proves `|quarkLoopLogWeight N Nf κ E U| ≤ 16 Nf N (16 |κ|)^|E|` (`|κ| ≤ 1/32`),
and proves `(wilsonDirac U κ).det.re ^ Nf = ∏ E ∈ boxLinkClusters lo L, (1 + quarkLoopPerturb ...)`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.Z2D4Thermo EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.Lie Filter Topology
open scoped BigOperators Matrix Real
noncomputable section

/-! ### 1. Oriented Steps, Shifts, Vertices, and Lattice Walks on `ℤ⁴` -/

abbrev DirStep := Fin 4 × Bool
def revDir (d : DirStep) : DirStep := (d.1, !d.2)
@[simp] lemma revDir_revDir (d : DirStep) : revDir (revDir d) = d := by cases d; simp [revDir]
def stepDirZ4 (x : SiteZ4) (d : DirStep) : SiteZ4 := if d.2 then unstepZ4 x d.1 else stepZ4 x d.1
def stepLinkZ4 (x : SiteZ4) (d : DirStep) : LinkZ4 := if d.2 then (d.1, unstepZ4 x d.1) else (d.1, x)
def stepSpinMat (d : DirStep) : Matrix (Fin 4) (Fin 4) ℂ :=
  if d.2 then (1 : Matrix (Fin 4) (Fin 4) ℂ) + γE d.1 else 1 - γE d.1
def stepColorMat {N : ℕ} (U : LinkZ4 → CompactSU N) (x : SiteZ4) (d : DirStep) : CompactSU N :=
  if d.2 then (U (stepLinkZ4 x d))⁻¹ else U (stepLinkZ4 x d)

/-- Translation embedding on `LinkZ4` by `w ∈ ℤ⁴`. -/
def shiftLinkZ4Emb (w : SiteZ4) : LinkZ4 ↪ LinkZ4 where
  toFun e := (e.1, shiftSiteZ4 w e.2)
  inj' := fun ⟨μ₁, x₁⟩ ⟨μ₂, x₂⟩ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (funext fun ρ => by have := congrFun h.2 ρ; simp [shiftSiteZ4] at this; omega)

@[simp] lemma shiftLinkZ4Emb_apply (w : SiteZ4) (e : LinkZ4) :
    shiftLinkZ4Emb w e = (e.1, shiftSiteZ4 w e.2) := rfl

lemma shiftSiteZ4_injective (w : SiteZ4) : Function.Injective (shiftSiteZ4 w) := fun a b h =>
  funext fun ρ => by have := congrFun h ρ; simp [shiftSiteZ4] at this; omega

lemma stepDirZ4_revDir (x : SiteZ4) (d : DirStep) : stepDirZ4 (stepDirZ4 x d) (revDir d) = x := by
  rcases d with ⟨μ, b⟩; cases b <;>
    (funext ρ; by_cases h : ρ = μ <;> simp [stepDirZ4, revDir, stepZ4, unstepZ4, h])

lemma stepLinkZ4_revDir (x : SiteZ4) (d : DirStep) : stepLinkZ4 (stepDirZ4 x d) (revDir d) = stepLinkZ4 x d := by
  rcases d with ⟨μ, b⟩; cases b <;>
    (refine Prod.ext rfl (funext fun ρ => ?_); by_cases h : ρ = μ <;>
      simp [stepDirZ4, stepLinkZ4, revDir, stepZ4, unstepZ4, h])

lemma stepSpinMat_mul_revDir (d : DirStep) : stepSpinMat d * stepSpinMat (revDir d) = 0 := by
  rcases d with ⟨μ, b⟩; cases b
  · have h := wilsonProjMinus_mul_plus μ
    simp only [wilsonProjMinus, wilsonProjPlus, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
    simpa [stepSpinMat, revDir, smul_smul] using congrArg ((4 : ℂ) • ·) h
  · have h := wilsonProjPlus_mul_minus μ
    simp only [wilsonProjMinus, wilsonProjPlus, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
    simpa [stepSpinMat, revDir, smul_smul] using congrArg ((4 : ℂ) • ·) h

lemma stepSpinMat_opNorm (d : DirStep) : ‖matOp (stepSpinMat d)‖ = 2 := by
  rcases d with ⟨μ, b⟩; cases b
  · rw [show stepSpinMat (μ, false) = (2 : ℂ) • wilsonProjMinus μ by ext i j; simp [stepSpinMat, wilsonProjMinus],
      matOp_smul, norm_smul, (wilsonProj_opNorm_eq_one μ).2, mul_one]; norm_num
  · rw [show stepSpinMat (μ, true) = (2 : ℂ) • wilsonProjPlus μ by ext i j; simp [stepSpinMat, wilsonProjPlus]; ring,
      matOp_smul, norm_smul, (wilsonProj_opNorm_eq_one μ).1, mul_one]; norm_num

def linkEndsZ4 (e : LinkZ4) : Finset SiteZ4 := {e.2, stepZ4 e.2 e.1}
def linkVertsZ4 (E : Finset LinkZ4) : Finset SiteZ4 := E.biUnion linkEndsZ4
lemma card_linkVertsZ4_le (E : Finset LinkZ4) : (linkVertsZ4 E).card ≤ 2 * E.card :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => Finset.card_le_two).trans_eq (by simp [mul_comm]))
lemma mem_linkEndsZ4_stepLinkZ4 (x : SiteZ4) (d : DirStep) :
    x ∈ linkEndsZ4 (stepLinkZ4 x d) ∧ stepDirZ4 x d ∈ linkEndsZ4 (stepLinkZ4 x d) := by
  rcases d with ⟨μ, b⟩; cases b
  · simp [stepLinkZ4, stepDirZ4, linkEndsZ4]
  · have h1 : stepZ4 (unstepZ4 x μ) μ = x := funext fun ρ => by by_cases h : ρ = μ <;> simp [stepZ4, unstepZ4, h]
    simp [stepLinkZ4, stepDirZ4, linkEndsZ4, h1]
def boxLinksZ4 (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset LinkZ4 := (Finset.univ : Finset (Link4D L)).image (embedLinkZ4 lo)
lemma mem_boxLinksZ4_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {e : LinkZ4} :
    e ∈ boxLinksZ4 lo L ↔ ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e := by simp [boxLinksZ4]
private lemma step4D_eq_stepSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (h : (x μ).1 < L μ) :
    step4D x μ h = stepSite x μ h := funext fun ρ => by by_cases hρ : ρ = μ <;> simp [step4D, stepSite, hρ]

lemma stepLinkZ4_mem_boxLinksZ4_iff {lo : SiteZ4} {L : Fin 4 → ℕ} (x : Site4D L) (d : DirStep) :
    stepLinkZ4 (embedSiteZ4 lo x) d ∈ boxLinksZ4 lo L ↔
      ∃ y : Site4D L, embedSiteZ4 lo y = stepDirZ4 (embedSiteZ4 lo x) d := by
  rcases d with ⟨μ, b⟩; cases b
  · simp only [stepLinkZ4, stepDirZ4, mem_boxLinksZ4_iff, exists_embedLinkZ4_iff, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨_, h2⟩
      have hx : (x μ).1 < L μ := by simp [embedSiteZ4] at h2; omega
      exact ⟨stepSite x μ hx, embedSiteZ4_stepSite lo x μ hx⟩
    · rintro ⟨y, hy⟩
      refine ⟨fun ρ => by simp [embedSiteZ4]; omega, ?_⟩
      have hμ := congrFun hy μ; simp only [embedSiteZ4, stepZ4, Function.update_self] at hμ ⊢; omega
  · simp only [stepLinkZ4, stepDirZ4, mem_boxLinksZ4_iff, exists_embedLinkZ4_iff, ↓reduceIte]
    constructor
    · rintro ⟨h1, _⟩
      have hpos : 0 < (x μ).1 := by
        have := h1 μ; simp only [embedSiteZ4, unstepZ4, Function.update_self] at this; omega
      have hxm : (x μ).1 < L μ + 1 := (x μ).2
      let y : Site4D L := fun ρ => if h : ρ = μ then ⟨(x μ).1 - 1, by subst h; omega⟩ else x ρ
      refine ⟨y, funext fun ρ => ?_⟩
      by_cases h : ρ = μ
      · subst h; simp only [y, ↓reduceDIte, embedSiteZ4, unstepZ4, Function.update_self]; omega
      · simp [y, h, embedSiteZ4, unstepZ4]
    · rintro ⟨y, hy⟩
      refine ⟨fun ρ => ?_, ?_⟩
      · have hρ := congrFun hy ρ
        by_cases h : ρ = μ
        · subst h; simp only [embedSiteZ4, unstepZ4, Function.update_self] at hρ ⊢; omega
        · simp only [embedSiteZ4, unstepZ4, Function.update_of_ne h] at hρ ⊢; omega
      · have hμ := congrFun hy μ; simp only [embedSiteZ4, unstepZ4, Function.update_self] at hμ ⊢; omega

/-- Walk position after `k` steps, walk endpoint, traversed link set, spin product, color holonomy. -/
def walkPos (x₀ : SiteZ4) : ∀ {n : ℕ}, (Fin n → DirStep) → ℕ → SiteZ4
  | 0, _, _ => x₀
  | _ + 1, _, 0 => x₀
  | n + 1, s, k + 1 => walkPos (stepDirZ4 x₀ (s 0)) (fun i : Fin n => s i.succ) k

def walkEnd (x₀ : SiteZ4) {n : ℕ} (s : Fin n → DirStep) : SiteZ4 := walkPos x₀ s n

def walkEdges (x₀ : SiteZ4) : ∀ {n : ℕ}, (Fin n → DirStep) → Finset LinkZ4
  | 0, _ => ∅
  | n + 1, s => insert (stepLinkZ4 x₀ (s 0)) (walkEdges (stepDirZ4 x₀ (s 0)) (fun i : Fin n => s i.succ))

def walkSpin : ∀ {n : ℕ}, (Fin n → DirStep) → Matrix (Fin 4) (Fin 4) ℂ
  | 0, _ => 1
  | n + 1, s => stepSpinMat (s 0) * walkSpin (fun i : Fin n => s i.succ)

def walkHol {N : ℕ} (U : LinkZ4 → CompactSU N) (x₀ : SiteZ4) : ∀ {n : ℕ}, (Fin n → DirStep) → CompactSU N
  | 0, _ => 1
  | n + 1, s => stepColorMat U x₀ (s 0) * walkHol U (stepDirZ4 x₀ (s 0)) (fun i : Fin n => s i.succ)

lemma card_walkEdges_le (x₀ : SiteZ4) : ∀ {n : ℕ} (s : Fin n → DirStep), (walkEdges x₀ s).card ≤ n
  | 0, _ => by simp [walkEdges]
  | n + 1, s => (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_walkEdges_le _ _))

lemma norm_walkSpin_opNorm_le : ∀ {n : ℕ} (s : Fin n → DirStep), ‖matOp (walkSpin s)‖ ≤ (2 : ℝ) ^ n
  | 0, _ => by simp [walkSpin, matOp_one]
  | n + 1, s => by
    rw [walkSpin, matOp_mul, pow_succ']
    exact (norm_mul_le _ _).trans
      (by rw [stepSpinMat_opNorm]; exact mul_le_mul_of_nonneg_left (norm_walkSpin_opNorm_le _) zero_le_two)

lemma norm_walkSpin_trace_le {n : ℕ} (s : Fin n → DirStep) : ‖(walkSpin s).trace‖ ≤ 4 * (2 : ℝ) ^ n := by
  simpa using (norm_matrix_trace_le_card_mul_matOp (walkSpin s)).trans
    (mul_le_mul_of_nonneg_left (norm_walkSpin_opNorm_le s) (by norm_num))

lemma norm_walkHol_trace_le {N n : ℕ} (U : LinkZ4 → CompactSU N) (x₀ : SiteZ4) (s : Fin n → DirStep) :
    ‖(walkHol U x₀ s).1.trace‖ ≤ (N : ℝ) := by
  rw [Matrix.trace]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N _ i i).trans_eq (by simp))

/-- Exact matrix-entry expansion of `(wilsonHopping U)^n` over lattice walks of length `n`. -/
theorem wilsonHopping_pow_apply_eq_walk_sum {N : ℕ} {L : Fin 4 → ℕ}
    (lo : SiteZ4) (U : Config4D N L) :
    ∀ (n : ℕ) (x y : Site4D L) (α β : Fin 4) (a b : Fin N),
      ((wilsonHopping U) ^ n) (x, α, a) (y, β, b) =
        ∑ s : Fin n → DirStep,
          if walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo y ∧
              walkEdges (embedSiteZ4 lo x) s ⊆ boxLinksZ4 lo L then
            (walkSpin s) α β * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo x) s).1 a b
          else 0
  | 0, x, y, α, β, a, b => by
    rw [pow_zero, Fintype.sum_unique]
    simp only [walkEnd, walkPos, walkEdges, walkSpin, walkHol, Finset.empty_subset, and_true,
      (embedSiteZ4_injective (lo := lo)).eq_iff, Matrix.one_apply, Prod.mk.injEq]
    by_cases hxy : x = y <;> by_cases hαβ : α = β <;> by_cases hab : a = b <;> simp [hxy, hαβ, hab]
  | n + 1, x, y, α, β, a, b => by
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep : ∀ z : Site4D L, ∀ γ : Fin 4, ∀ c : Fin N,
        wilsonHopping U (x, α, a) (z, γ, c) =
          ∑ d : DirStep,
            if stepDirZ4 (embedSiteZ4 lo x) d = embedSiteZ4 lo z ∧
                stepLinkZ4 (embedSiteZ4 lo x) d ∈ boxLinksZ4 lo L then
              (stepSpinMat d) α γ * (stepColorMat (extendBoxSUN lo U) (embedSiteZ4 lo x) d).1 a c
            else 0 := fun z γ c => by
      simp only [wilsonHopping, Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [wilsonHoppingDir, add_comm]
      congr 1
      · by_cases h : (z μ).1 < L μ
        · by_cases hxz : x = step4D z μ h
          · subst hxz
            have hemb : embedSiteZ4 lo (step4D z μ h) = stepZ4 (embedSiteZ4 lo z) μ := by
              rw [step4D_eq_stepSite, embedSiteZ4_stepSite]
            have hdir : stepDirZ4 (embedSiteZ4 lo (step4D z μ h)) (μ, true) = embedSiteZ4 lo z := by
              rw [stepDirZ4, if_pos rfl, hemb]
              funext ρ; by_cases hρ : ρ = μ <;> simp [stepZ4, unstepZ4, hρ]
            have hlnk : stepLinkZ4 (embedSiteZ4 lo (step4D z μ h)) (μ, true) = embedLinkZ4 lo ⟨μ, ⟨z, h⟩⟩ := by
              rw [stepLinkZ4, if_pos rfl, hemb]
              refine Prod.ext rfl (funext fun ρ => ?_); by_cases hρ : ρ = μ <;> simp [stepZ4, unstepZ4, hρ]
            rw [dif_pos h, if_pos rfl, if_pos ⟨hdir, by rw [hlnk]; exact mem_boxLinksZ4_iff.mpr ⟨_, rfl⟩⟩]
            simp only [stepSpinMat, stepColorMat, hlnk, ↓reduceIte, extendBoxSUN_embedLinkZ4]; rfl
          · rw [dif_pos h, if_neg hxz, if_neg]
            rintro ⟨hdir, _⟩; apply hxz; apply embedSiteZ4_injective (lo := lo)
            rw [step4D_eq_stepSite, embedSiteZ4_stepSite, ← hdir]
            funext ρ; by_cases hρ : ρ = μ <;> simp [stepDirZ4, stepZ4, unstepZ4, hρ]
        · rw [dif_neg h, if_neg]
          rintro ⟨hdir, _⟩
          have hμ := congrFun hdir μ
          simp only [stepDirZ4, ↓reduceIte, embedSiteZ4, unstepZ4, Function.update_self] at hμ; omega
      · by_cases h : (x μ).1 < L μ
        · by_cases hzx : z = step4D x μ h
          · subst hzx
            have hdir : stepDirZ4 (embedSiteZ4 lo x) (μ, false) = embedSiteZ4 lo (step4D x μ h) := by
              rw [step4D_eq_stepSite, embedSiteZ4_stepSite]; rfl
            have hlnk : stepLinkZ4 (embedSiteZ4 lo x) (μ, false) = embedLinkZ4 lo ⟨μ, ⟨x, h⟩⟩ := rfl
            rw [dif_pos h, if_pos rfl, if_pos ⟨hdir, by rw [hlnk]; exact mem_boxLinksZ4_iff.mpr ⟨_, rfl⟩⟩]
            simp only [stepSpinMat, stepColorMat, hlnk, Bool.false_eq_true, ↓reduceIte, extendBoxSUN_embedLinkZ4]; rfl
          · rw [dif_pos h, if_neg hzx, if_neg]
            rintro ⟨hdir, _⟩; apply hzx; apply embedSiteZ4_injective (lo := lo)
            rw [step4D_eq_stepSite, embedSiteZ4_stepSite, ← hdir]; rfl
        · rw [dif_neg h, if_neg]
          rintro ⟨_, hmem⟩
          rw [stepLinkZ4, if_neg (by simp), mem_boxLinksZ4_iff, exists_embedLinkZ4_iff] at hmem
          simp only [embedSiteZ4] at hmem; omega
    simp_rw [hstep, wilsonHopping_pow_apply_eq_walk_sum lo U n]
    let eFin : (Fin (n + 1) → DirStep) ≃ DirStep × (Fin n → DirStep) :=
      { toFun := fun s => (s 0, fun i => s i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun s => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl) }
    conv_rhs =>
      rw [Fintype.sum_equiv eFin _ (fun p =>
          if walkEnd (stepDirZ4 (embedSiteZ4 lo x) p.1) p.2 = embedSiteZ4 lo y ∧
              insert (stepLinkZ4 (embedSiteZ4 lo x) p.1) (walkEdges (stepDirZ4 (embedSiteZ4 lo x) p.1) p.2) ⊆ boxLinksZ4 lo L then
            (stepSpinMat p.1 * walkSpin p.2) α β *
              (stepColorMat (extendBoxSUN lo U) (embedSiteZ4 lo x) p.1 *
                walkHol (extendBoxSUN lo U) (stepDirZ4 (embedSiteZ4 lo x) p.1) p.2).1 a b
          else 0) (fun s => by rfl), Fintype.sum_prod_type]
    have hrearr : (∑ z : Site4D L, ∑ p : Fin 4 × Fin N,
        (∑ d : DirStep, if stepDirZ4 (embedSiteZ4 lo x) d = embedSiteZ4 lo z ∧ stepLinkZ4 (embedSiteZ4 lo x) d ∈ boxLinksZ4 lo L then
          stepSpinMat d α p.1 * (stepColorMat (extendBoxSUN lo U) (embedSiteZ4 lo x) d).1 a p.2 else 0) *
        (∑ t : Fin n → DirStep, if walkEnd (embedSiteZ4 lo z) t = embedSiteZ4 lo y ∧ walkEdges (embedSiteZ4 lo z) t ⊆ boxLinksZ4 lo L then
          walkSpin t p.1 β * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo z) t).1 p.2 b else 0)) =
      ∑ d : DirStep, ∑ t : Fin n → DirStep, ∑ z : Site4D L,
        if (stepDirZ4 (embedSiteZ4 lo x) d = embedSiteZ4 lo z ∧ stepLinkZ4 (embedSiteZ4 lo x) d ∈ boxLinksZ4 lo L) ∧
            (walkEnd (embedSiteZ4 lo z) t = embedSiteZ4 lo y ∧ walkEdges (embedSiteZ4 lo z) t ⊆ boxLinksZ4 lo L) then
          (stepSpinMat d * walkSpin t) α β *
            (stepColorMat (extendBoxSUN lo U) (embedSiteZ4 lo x) d * walkHol (extendBoxSUN lo U) (embedSiteZ4 lo z) t).1 a b
        else 0 := by
      trans ∑ z : Site4D L, ∑ d : DirStep, ∑ t : Fin n → DirStep,
          if (stepDirZ4 (embedSiteZ4 lo x) d = embedSiteZ4 lo z ∧ stepLinkZ4 (embedSiteZ4 lo x) d ∈ boxLinksZ4 lo L) ∧
              (walkEnd (embedSiteZ4 lo z) t = embedSiteZ4 lo y ∧ walkEdges (embedSiteZ4 lo z) t ⊆ boxLinksZ4 lo L) then
            (stepSpinMat d * walkSpin t) α β *
              (stepColorMat (extendBoxSUN lo U) (embedSiteZ4 lo x) d * walkHol (extendBoxSUN lo U) (embedSiteZ4 lo z) t).1 a b
          else 0
      · refine Finset.sum_congr rfl fun z _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hc1 : stepDirZ4 (embedSiteZ4 lo x) d = embedSiteZ4 lo z ∧ stepLinkZ4 (embedSiteZ4 lo x) d ∈ boxLinksZ4 lo L
        · by_cases hc2 : walkEnd (embedSiteZ4 lo z) t = embedSiteZ4 lo y ∧ walkEdges (embedSiteZ4 lo z) t ⊆ boxLinksZ4 lo L
          · simp only [hc1, hc2, and_self, ↓reduceIte, Fintype.sum_prod_type, Matrix.mul_apply, Submonoid.coe_mul, Finset.sum_mul, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun c _ => by ring
          · simp only [hc1, hc2, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        · simp only [hc1, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    rw [hrearr]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hlnk : stepLinkZ4 (embedSiteZ4 lo x) d ∈ boxLinksZ4 lo L
    · obtain ⟨z₀, hz₀⟩ := (stepLinkZ4_mem_boxLinksZ4_iff x d).mp hlnk
      rw [Finset.sum_eq_single z₀]
      · simp only [hz₀, hlnk, and_self, true_and, Finset.insert_subset_iff]
      · intro z _ hzne; rw [if_neg]; rintro ⟨⟨heq, _⟩, _⟩
        exact hzne (embedSiteZ4_injective lo (hz₀.trans heq).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun z _ => if_neg fun h => hlnk h.1.2,
        if_neg fun h => hlnk ((Finset.insert_subset_iff.mp h.2).1)]

/-! ### 2. Vertex-Connected Link Clusters & Exact Trace Grouping -/

def linkAdjInZ4 (E : Finset LinkZ4) (e₁ e₂ : LinkZ4) : Prop :=
  e₁ ∈ E ∧ e₂ ∈ E ∧ ¬ Disjoint (linkEndsZ4 e₁) (linkEndsZ4 e₂)

def IsVertConnectedZ4 (E : Finset LinkZ4) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, Relation.ReflTransGen (linkAdjInZ4 E) e₁ e₂

/-- All nonempty vertex-connected link subsets of `[lo, lo + L]`. -/
def boxLinkClusters (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset (Finset LinkZ4) := by
  classical exact (boxLinksZ4 lo L).powerset.filter (fun E => E.Nonempty ∧ IsVertConnectedZ4 E)

lemma mem_boxLinkClusters_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {E : Finset LinkZ4} :
    E ∈ boxLinkClusters lo L ↔ E ⊆ boxLinksZ4 lo L ∧ E.Nonempty ∧ IsVertConnectedZ4 E := by
  classical simp [boxLinkClusters]

lemma walkEdges_nonempty_and_vertConnected (x₀ : SiteZ4) :
    ∀ {n : ℕ} (s : Fin (n + 1) → DirStep),
      (walkEdges x₀ s).Nonempty ∧ IsVertConnectedZ4 (walkEdges x₀ s)
  | 0, s => by
    refine ⟨⟨stepLinkZ4 x₀ (s 0), by simp [walkEdges]⟩, fun e₁ h₁ e₂ h₂ => ?_⟩
    simp only [walkEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at h₁ h₂
    subst h₁; subst h₂; exact .refl
  | n + 1, s => by
    set e₀ := stepLinkZ4 x₀ (s 0)
    set x₁ := stepDirZ4 x₀ (s 0)
    set t : Fin (n + 1) → DirStep := fun i => s i.succ
    have ih := walkEdges_nonempty_and_vertConnected x₁ t
    have hE : walkEdges x₀ s = insert e₀ (walkEdges x₁ t) := rfl
    have he₁_mem : stepLinkZ4 x₁ (t 0) ∈ walkEdges x₁ t := Finset.mem_insert_self _ _
    have hadj01 : linkAdjInZ4 (walkEdges x₀ s) e₀ (stepLinkZ4 x₁ (t 0)) := by
      refine ⟨by rw [hE]; exact Finset.mem_insert_self _ _, by rw [hE]; exact Finset.mem_insert_of_mem he₁_mem, ?_⟩
      rw [Finset.not_disjoint_iff]
      exact ⟨x₁, (mem_linkEndsZ4_stepLinkZ4 x₀ (s 0)).2, (mem_linkEndsZ4_stepLinkZ4 x₁ (t 0)).1⟩
    have hmono : ∀ {a b}, Relation.ReflTransGen (linkAdjInZ4 (walkEdges x₁ t)) a b →
        Relation.ReflTransGen (linkAdjInZ4 (walkEdges x₀ s)) a b := fun h => by
      induction h with
      | refl => exact .refl
      | tail _ hab ihp => exact ihp.tail ⟨by rw [hE]; exact Finset.mem_insert_of_mem hab.1,
          by rw [hE]; exact Finset.mem_insert_of_mem hab.2.1, hab.2.2⟩
    refine ⟨⟨e₀, by rw [hE]; exact Finset.mem_insert_self _ _⟩, fun a ha b hb => ?_⟩
    rw [hE, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact .refl
    · exact (Relation.ReflTransGen.single hadj01).trans (hmono (ih.2 _ he₁_mem _ hb))
    · have hadj10 : linkAdjInZ4 (walkEdges x₀ s) (stepLinkZ4 x₁ (t 0)) e₀ :=
        ⟨hadj01.2.1, hadj01.1, fun hd => hadj01.2.2 hd.symm⟩
      exact (hmono (ih.2 _ ha _ he₁_mem)).trans (Relation.ReflTransGen.single hadj10)
    · exact hmono (ih.2 _ ha _ hb)

/-- Box-independent closed-walk contribution of length `n` with exact link support `E`. -/
def walkContrib {N : ℕ} (U : LinkZ4 → CompactSU N) (n : ℕ) (E : Finset LinkZ4) : ℂ :=
  ∑ x ∈ linkVertsZ4 E, ∑ s : Fin n → DirStep,
    if walkEnd x s = x ∧ walkEdges x s = E then
      (walkSpin s).trace * (walkHol U x s).1.trace
    else 0

lemma walkContrib_eq_zero_of_lt {N : ℕ} (U : LinkZ4 → CompactSU N) {n : ℕ} {E : Finset LinkZ4}
    (h : n < E.card) : walkContrib U n E = 0 := by
  unfold walkContrib
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun s _ => ?_
  rw [if_neg]; rintro ⟨_, rfl⟩; exact absurd (card_walkEdges_le x s) (not_le.mpr h)

lemma norm_walkContrib_le {N : ℕ} (U : LinkZ4 → CompactSU N) (n : ℕ) (E : Finset LinkZ4) :
    ‖walkContrib U n E‖ ≤ 8 * (E.card : ℝ) * (N : ℝ) * (16 : ℝ) ^ n := by
  unfold walkContrib
  calc ‖∑ x ∈ linkVertsZ4 E, ∑ s : Fin n → DirStep,
          if walkEnd x s = x ∧ walkEdges x s = E then (walkSpin s).trace * (walkHol U x s).1.trace else 0‖
      ≤ ∑ x ∈ linkVertsZ4 E, ∑ s : Fin n → DirStep,
          ‖if walkEnd x s = x ∧ walkEdges x s = E then (walkSpin s).trace * (walkHol U x s).1.trace else 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _x ∈ linkVertsZ4 E, ∑ _s : Fin n → DirStep, (4 * (2 : ℝ) ^ n * (N : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · rw [norm_mul]; exact mul_le_mul (norm_walkSpin_trace_le s) (norm_walkHol_trace_le U x s) (norm_nonneg _) (by positivity)
        · rw [norm_zero]; positivity
    _ = ((linkVertsZ4 E).card : ℝ) * ((8 : ℝ) ^ n * (4 * (2 : ℝ) ^ n * (N : ℝ))) := by
        simp [Fintype.card_pi, Fintype.card_prod]
    _ ≤ (2 * (E.card : ℝ)) * ((8 : ℝ) ^ n * (4 * (2 : ℝ) ^ n * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_linkVertsZ4_le E) (by positivity)
    _ = 8 * (E.card : ℝ) * (N : ℝ) * (16 : ℝ) ^ n := by
        have h16 : (16 : ℝ) ^ n = (8 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        rw [h16]; ring

lemma walkContrib_eq_of_eq_on {N : ℕ} {U V : LinkZ4 → CompactSU N} {n : ℕ} {E : Finset LinkZ4}
    (hUV : ∀ e ∈ E, U e = V e) : walkContrib U n E = walkContrib V n E := by
  have hhol : ∀ {m : ℕ} (x : SiteZ4) (s : Fin m → DirStep), walkEdges x s ⊆ E → walkHol U x s = walkHol V x s := by
    intro m; induction m with
    | zero => intros; rfl
    | succ k ih =>
      intro x s hsub
      rw [walkEdges, Finset.insert_subset_iff] at hsub
      simp only [walkHol, stepColorMat, hUV _ hsub.1]
      congr 1; exact ih _ _ hsub.2
  unfold walkContrib
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [hhol x s h.2.le]
  · rfl

lemma walkContrib_shift {N : ℕ} (w : SiteZ4) (U : LinkZ4 → CompactSU N) (n : ℕ) (E : Finset LinkZ4) :
    walkContrib U n (E.map (shiftLinkZ4Emb w)) = walkContrib (fun e => U (shiftLinkZ4Emb w e)) n E := by
  have hstepD : ∀ x d, stepDirZ4 (shiftSiteZ4 w x) d = shiftSiteZ4 w (stepDirZ4 x d) := fun x ⟨μ, b⟩ => by
    cases b <;> (funext ρ; by_cases h : ρ = μ <;> (simp [stepDirZ4, shiftSiteZ4, stepZ4, unstepZ4, h]; try ring))
  have hstepL : ∀ x d, stepLinkZ4 (shiftSiteZ4 w x) d = shiftLinkZ4Emb w (stepLinkZ4 x d) := fun x ⟨μ, b⟩ => by
    cases b <;> (refine Prod.ext rfl (funext fun ρ => ?_); by_cases h : ρ = μ <;>
      simp [stepLinkZ4, shiftLinkZ4Emb_apply, shiftSiteZ4, unstepZ4, h]; try ring)
  have hpos : ∀ {m : ℕ} x (s : Fin m → DirStep) k, walkPos (shiftSiteZ4 w x) s k = shiftSiteZ4 w (walkPos x s k) := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih => intro x s k; cases k with | zero => rfl | succ k => simp only [walkPos, hstepD]; exact ih _ _ _
  have hedges : ∀ {m : ℕ} x (s : Fin m → DirStep), walkEdges (shiftSiteZ4 w x) s = (walkEdges x s).map (shiftLinkZ4Emb w) := by
    intro m; induction m with
    | zero => intros; simp [walkEdges]
    | succ m ih => intro x s; simp only [walkEdges, hstepL, hstepD, ih, Finset.map_insert]
  have hhol : ∀ {m : ℕ} x (s : Fin m → DirStep),
      walkHol U (shiftSiteZ4 w x) s = walkHol (fun e => U (shiftLinkZ4Emb w e)) x s := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih => intro x s; simp only [walkHol, stepColorMat, hstepL, hstepD, ih]
  let shV : SiteZ4 ↪ SiteZ4 := ⟨shiftSiteZ4 w, shiftSiteZ4_injective w⟩
  have hverts : linkVertsZ4 (E.map (shiftLinkZ4Emb w)) = (linkVertsZ4 E).map shV := by
    ext v; simp only [linkVertsZ4, Finset.mem_biUnion, Finset.mem_map, linkEndsZ4, Finset.mem_insert,
      Finset.mem_singleton, shV, Function.Embedding.coeFn_mk, shiftLinkZ4Emb_apply]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl | rfl⟩
      · exact ⟨e.2, ⟨e, he, Or.inl rfl⟩, rfl⟩
      · refine ⟨stepZ4 e.2 e.1, ⟨e, he, Or.inr rfl⟩, funext fun ρ => ?_⟩
        by_cases h : ρ = e.1 <;> (simp [shiftSiteZ4, stepZ4, h]; try ring)
    · rintro ⟨x, ⟨e, he, rfl | rfl⟩, rfl⟩
      · exact ⟨shiftLinkZ4Emb w e, ⟨e, he, rfl⟩, Or.inl rfl⟩
      · refine ⟨shiftLinkZ4Emb w e, ⟨e, he, rfl⟩, Or.inr (funext fun ρ => ?_)⟩
        by_cases h : ρ = e.1 <;> (simp [shiftLinkZ4Emb_apply, shiftSiteZ4, stepZ4, h]; try ring)
  unfold walkContrib; rw [hverts, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
  change (if walkEnd (shiftSiteZ4 w x) s = shiftSiteZ4 w x ∧ walkEdges (shiftSiteZ4 w x) s = E.map (shiftLinkZ4Emb w) then
      (walkSpin s).trace * (walkHol U (shiftSiteZ4 w x) s).1.trace else 0) = _
  simp only [walkEnd, hpos, (shiftSiteZ4_injective w).eq_iff, hedges, Finset.map_inj, hhol]; rfl

/-- Exact grouping of `Tr(H_W(U)^(n+1))` by nonempty vertex-connected link support `E ⊆ boxLinksZ4 lo L`. -/
theorem wilsonHopping_pow_trace_eq_sum_walkContrib {N : ℕ} {L : Fin 4 → ℕ}
    (lo : SiteZ4) (U : Config4D N L) (n : ℕ) :
    ((wilsonHopping U) ^ (n + 1)).trace =
      ∑ E ∈ boxLinkClusters lo L, walkContrib (extendBoxSUN lo U) (n + 1) E := by
  have htr : ((wilsonHopping U) ^ (n + 1)).trace =
      ∑ x : Site4D L, ∑ s : Fin (n + 1) → DirStep,
        if walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo x ∧
            walkEdges (embedSiteZ4 lo x) s ⊆ boxLinksZ4 lo L then
          (walkSpin s).trace * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo x) s).1.trace
        else 0 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [Fintype.sum_prod_type]
    have hdiag : ∀ α : Fin 4, ∀ a : Fin N,
        ((wilsonHopping U) ^ (n + 1)) (x, α, a) (x, α, a) =
          ∑ s : Fin (n + 1) → DirStep,
            if walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo x ∧
                walkEdges (embedSiteZ4 lo x) s ⊆ boxLinksZ4 lo L then
              (walkSpin s) α α * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo x) s).1 a a
            else 0 := fun α a => wilsonHopping_pow_apply_eq_walk_sum lo U (n + 1) x x α α a a
    change ∑ α : Fin 4, ∑ a : Fin N, ((wilsonHopping U) ^ (n + 1)) (x, α, a) (x, α, a) = _
    simp_rw [hdiag]
    trans ∑ s : Fin (n + 1) → DirStep, ∑ α : Fin 4, ∑ a : Fin N,
        if walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo x ∧
            walkEdges (embedSiteZ4 lo x) s ⊆ boxLinksZ4 lo L then
          walkSpin s α α * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo x) s).1 a a
        else 0
    · trans ∑ α : Fin 4, ∑ s : Fin (n + 1) → DirStep, ∑ a : Fin N,
          if walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo x ∧
              walkEdges (embedSiteZ4 lo x) s ⊆ boxLinksZ4 lo L then
            walkSpin s α α * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo x) s).1 a a
          else 0
      · exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo x ∧ walkEdges (embedSiteZ4 lo x) s ⊆ boxLinksZ4 lo L
      · simp only [h, and_self, ↓reduceIte, Matrix.trace, Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        rfl
      · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  rw [htr]
  have hRHS : ∑ E ∈ boxLinkClusters lo L, walkContrib (extendBoxSUN lo U) (n + 1) E =
      ∑ E ∈ boxLinkClusters lo L, ∑ x : Site4D L, ∑ s : Fin (n + 1) → DirStep,
        if walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo x ∧ walkEdges (embedSiteZ4 lo x) s = E then
          (walkSpin s).trace * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo x) s).1.trace
        else 0 := by
    refine Finset.sum_congr rfl fun E hE => ?_
    have hEsub : E ⊆ boxLinksZ4 lo L := (mem_boxLinkClusters_iff.mp hE).1
    have hVsub : linkVertsZ4 E ⊆ Finset.univ.image (embedSiteZ4 lo) := fun v hv => by
      rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
      rcases mem_boxLinksZ4_iff.mp (hEsub he) with ⟨⟨μ, ⟨w, hw⟩⟩, rfl⟩
      simp only [linkEndsZ4, Finset.mem_insert, Finset.mem_singleton, embedLinkZ4_eq] at hve
      rcases hve with rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
      · rw [← embedSiteZ4_stepSite lo w μ hw]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    unfold walkContrib
    rw [Finset.sum_subset hVsub (fun v _ hv => Finset.sum_eq_zero fun s _ => if_neg fun hEq => by
          apply hv; rw [← hEq.2]
          exact Finset.mem_biUnion.mpr ⟨stepLinkZ4 v (s 0), Finset.mem_insert_self _ _, (mem_linkEndsZ4_stepLinkZ4 v (s 0)).1⟩),
      Finset.sum_image fun _ _ _ _ h => embedSiteZ4_injective lo h]
  rw [hRHS]
  have hswap : (∑ E ∈ boxLinkClusters lo L, ∑ x : Site4D L, ∑ s : Fin (n + 1) → DirStep,
      if walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo x ∧ walkEdges (embedSiteZ4 lo x) s = E then
        (walkSpin s).trace * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo x) s).1.trace else 0) =
      ∑ x : Site4D L, ∑ s : Fin (n + 1) → DirStep, ∑ E ∈ boxLinkClusters lo L,
        if walkEnd (embedSiteZ4 lo x) s = embedSiteZ4 lo x ∧ walkEdges (embedSiteZ4 lo x) s = E then
          (walkSpin s).trace * (walkHol (extendBoxSUN lo U) (embedSiteZ4 lo x) s).1.trace else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hsub : walkEdges (embedSiteZ4 lo x) s ⊆ boxLinksZ4 lo L
  · have hmem : walkEdges (embedSiteZ4 lo x) s ∈ boxLinkClusters lo L :=
      mem_boxLinkClusters_iff.mpr ⟨hsub, walkEdges_nonempty_and_vertConnected _ s⟩
    rw [Finset.sum_eq_single (walkEdges (embedSiteZ4 lo x) s)]
    · simp [hsub]
    · intro E _ hne; rw [if_neg]; rintro ⟨_, hEq⟩; exact hne hEq.symm
    · intro h; exact absurd hmem h
  · rw [if_neg fun h => hsub h.2, Finset.sum_eq_zero fun E hE => if_neg fun ⟨_, hEq⟩ =>
        hsub (hEq ▸ (mem_boxLinkClusters_iff.mp hE).1)]

/-! ### 3. Box-Independent Quark-Loop Weights, Mayer Factors, and Exact Determinant Factorization -/

def quarkLoopLogWeight (N Nf : ℕ) (κ : ℝ) (E : Finset LinkZ4) (U : LinkZ4 → CompactSU N) : ℝ :=
  -(Nf : ℝ) * ∑' n : ℕ, (κ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (walkContrib U (n + 1) E).re
def quarkLoopPerturb (N Nf : ℕ) (κ : ℝ) (E : Finset LinkZ4) (U : LinkZ4 → CompactSU N) : ℝ :=
  Real.exp (quarkLoopLogWeight N Nf κ E U) - 1
lemma quarkLoopLogWeight_eq_of_eq_on {N Nf : ℕ} {κ : ℝ} {E : Finset LinkZ4}
    {U V : LinkZ4 → CompactSU N} (hUV : ∀ e ∈ E, U e = V e) :
    quarkLoopLogWeight N Nf κ E U = quarkLoopLogWeight N Nf κ E V := by
  unfold quarkLoopLogWeight; congr 2; ext n; rw [walkContrib_eq_of_eq_on hUV]
lemma quarkLoopPerturb_eq_of_eq_on {N Nf : ℕ} {κ : ℝ} {E : Finset LinkZ4}
    {U V : LinkZ4 → CompactSU N} (hUV : ∀ e ∈ E, U e = V e) :
    quarkLoopPerturb N Nf κ E U = quarkLoopPerturb N Nf κ E V := by
  unfold quarkLoopPerturb; rw [quarkLoopLogWeight_eq_of_eq_on hUV]
lemma quarkLoopLogWeight_shift {N Nf : ℕ} (κ : ℝ) (w : SiteZ4) (E : Finset LinkZ4) (U : LinkZ4 → CompactSU N) :
    quarkLoopLogWeight N Nf κ (E.map (shiftLinkZ4Emb w)) U = quarkLoopLogWeight N Nf κ E (fun e => U (shiftLinkZ4Emb w e)) := by
  unfold quarkLoopLogWeight; congr 2; ext n; rw [walkContrib_shift]
lemma quarkLoopPerturb_shift {N Nf : ℕ} (κ : ℝ) (w : SiteZ4) (E : Finset LinkZ4) (U : LinkZ4 → CompactSU N) :
    quarkLoopPerturb N Nf κ (E.map (shiftLinkZ4Emb w)) U = quarkLoopPerturb N Nf κ E (fun e => U (shiftLinkZ4Emb w e)) := by
  unfold quarkLoopPerturb; rw [quarkLoopLogWeight_shift]

lemma walkContrib_term_norm_le {N : ℕ} (κ : ℝ) (E : Finset LinkZ4) (U : LinkZ4 → CompactSU N) (n : ℕ) :
    ‖(κ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (walkContrib U (n + 1) E).re‖ ≤
      8 * (N : ℝ) * (16 * |κ|) ^ (n + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  by_cases hlt : n + 1 < E.card
  · rw [walkContrib_eq_zero_of_lt U hlt]; simp; positivity
  · push Not at hlt
    have hre := (Complex.abs_re_le_norm _).trans (norm_walkContrib_le U (n + 1) E)
    have hdiv : (E.card : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hlt) (by positivity)
    calc |κ| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * |(walkContrib U (n + 1) E).re|
        ≤ |κ| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * (8 * (E.card : ℝ) * (N : ℝ) * (16 : ℝ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hre (by positivity)
      _ = 8 * ((E.card : ℝ) / ((n + 1 : ℕ) : ℝ)) * (N : ℝ) * (16 * |κ|) ^ (n + 1) := by rw [mul_pow]; ring
      _ ≤ 8 * 1 * (N : ℝ) * (16 * |κ|) ^ (n + 1) := by gcongr
      _ = 8 * (N : ℝ) * (16 * |κ|) ^ (n + 1) := by ring

lemma summable_walkContrib_term {N : ℕ} {κ : ℝ} (hκ : |κ| ≤ 1 / 32)
    (E : Finset LinkZ4) (U : LinkZ4 → CompactSU N) :
    Summable (fun n : ℕ => (κ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (walkContrib U (n + 1) E).re) := by
  have h16_lt : 16 * |κ| < 1 := by linarith
  refine Summable.of_norm_bounded (g := fun n : ℕ => 8 * (N : ℝ) * (16 * |κ|) ^ (n + 1)) ?_ (walkContrib_term_norm_le κ E U)
  exact (((summable_geometric_of_lt_one (r := 16 * |κ|) (by positivity) h16_lt).mul_left (16 * |κ|)).mul_left
    (8 * (N : ℝ))).congr fun n => by rw [pow_succ']

/-- Uniform exponential decay of `quarkLoopLogWeight`: `|w(E, U)| ≤ 16 Nf N (16 |κ|)^|E|` for `|κ| ≤ 1/32`. -/
theorem abs_quarkLoopLogWeight_le (N Nf : ℕ) {κ : ℝ} (hκ : |κ| ≤ 1 / 32)
    {E : Finset LinkZ4} (hE : E.Nonempty) (U : LinkZ4 → CompactSU N) :
    |quarkLoopLogWeight N Nf κ E U| ≤ 16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card := by
  have hpos : 1 ≤ E.card := Finset.one_le_card.mpr hE
  have h16_lt : 16 * |κ| < 1 := by linarith
  let f : ℕ → ℝ := fun n => (κ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (walkContrib U (n + 1) E).re
  let g : ℕ → ℝ := fun n => if n + 1 < E.card then 0 else 8 * (N : ℝ) * (16 * |κ|) ^ (n + 1)
  have hfg : ∀ n, ‖f n‖ ≤ g n := fun n => by
    dsimp only [f, g]; split_ifs with hlt
    · rw [walkContrib_eq_zero_of_lt U hlt]; simp
    · exact walkContrib_term_norm_le κ E U n
  have hgsumm : Summable g := Summable.of_nonneg_of_le (f := fun n : ℕ => 8 * (N : ℝ) * (16 * |κ|) ^ (n + 1))
    (fun n => by dsimp only [g]; split_ifs <;> positivity)
    (fun n => by dsimp only [g]; split_ifs <;> [positivity; exact le_rfl])
    ((((summable_geometric_of_lt_one (r := 16 * |κ|) (by positivity) h16_lt).mul_left (16 * |κ|)).mul_left
      (8 * (N : ℝ))).congr fun n => by rw [pow_succ'])
  have htsum_g : ∑' n : ℕ, g n ≤ 16 * (N : ℝ) * (16 * |κ|) ^ E.card := by
    have hshift : ∑' n : ℕ, g n = ∑' k : ℕ, 8 * (N : ℝ) * (16 * |κ|) ^ (E.card + k) := by
      rw [← hgsumm.sum_add_tsum_nat_add (E.card - 1)]
      rw [Finset.sum_eq_zero fun n hn => if_pos (by have := Finset.mem_range.mp hn; omega), zero_add]
      refine tsum_congr fun k => ?_
      dsimp only [g]; rw [if_neg (by omega), show k + (E.card - 1) + 1 = E.card + k by omega]
    rw [hshift]
    have hfac : ∑' k : ℕ, 8 * (N : ℝ) * (16 * |κ|) ^ (E.card + k) =
        8 * (N : ℝ) * (16 * |κ|) ^ E.card * ∑' k : ℕ, (16 * |κ|) ^ k := by
      rw [← tsum_mul_left]; refine tsum_congr fun k => by rw [pow_add]; ring
    rw [hfac, tsum_geometric_of_lt_one (by positivity) h16_lt]
    have hinv : (1 - 16 * |κ|)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    calc 8 * (N : ℝ) * (16 * |κ|) ^ E.card * (1 - 16 * |κ|)⁻¹
        ≤ 8 * (N : ℝ) * (16 * |κ|) ^ E.card * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 16 * (N : ℝ) * (16 * |κ|) ^ E.card := by ring
  unfold quarkLoopLogWeight; rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg Nf)]
  have hf : Summable f := summable_walkContrib_term hκ E U
  have h1 : |∑' n : ℕ, f n| ≤ ∑' n : ℕ, g n := by
    simpa [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hf.norm).trans (Summable.tsum_le_tsum hfg hf.norm hgsumm)
  calc (Nf : ℝ) * |∑' n : ℕ, f n| ≤ (Nf : ℝ) * (16 * (N : ℝ) * (16 * |κ|) ^ E.card) :=
        mul_le_mul_of_nonneg_left (h1.trans htsum_g) (Nat.cast_nonneg _)
    _ = 16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card := by ring

/-- Exact factorization of the `Nf`-flavor Wilson determinant into connected quark-loop Mayer factors. -/
theorem wilsonDirac_det_re_pow_eq_prod_one_add {N : ℕ} {L : Fin 4 → ℕ}
    (lo : SiteZ4) (U : Config4D N L) {κ : ℝ} (hκ : |κ| ≤ 1 / 32) (Nf : ℕ) :
    (wilsonDirac U κ).det.re ^ Nf =
      ∏ E ∈ boxLinkClusters lo L, (1 + quarkLoopPerturb N Nf κ E (extendBoxSUN lo U)) := by
  rw [wilsonDirac_det_re_pow_eq_exp U (by linarith) Nf]
  have h1 : ∀ E ∈ boxLinkClusters lo L, 1 + quarkLoopPerturb N Nf κ E (extendBoxSUN lo U) =
      Real.exp (quarkLoopLogWeight N Nf κ E (extendBoxSUN lo U)) := fun _ _ => by unfold quarkLoopPerturb; ring
  rw [Finset.prod_congr rfl h1, ← Real.exp_sum]; congr 1
  simp only [quarkLoopLogWeight, ← Finset.mul_sum]; congr 1
  rw [← Summable.tsum_finsetSum fun E _ => summable_walkContrib_term hκ E (extendBoxSUN lo U)]
  refine tsum_congr fun n => ?_
  rw [wilsonHopping_pow_trace_eq_sum_walkContrib lo U n, Complex.re_sum, Finset.mul_sum]

end

end EverythingIsALie.LatticeGauge.WilsonFermions4D
