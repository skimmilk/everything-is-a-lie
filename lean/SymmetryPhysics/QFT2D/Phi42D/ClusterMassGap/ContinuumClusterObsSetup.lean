/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBulkAct
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterKP

/-!
# Smeared Field Observables and Exact Block Derivative Expansion

Sets up finite-volume smeared linear-product observables `smearedProd` and establishes the exact
Leibniz–Faà-di-Bruno derivative decomposition of localized observable block weights `obsBlockW`:

1. **Smeared observables (`smearedField`, `smearedProd`, `obsBlockW`):**
   smoothness (`isSmoothPoly_*`), locality (`dependsOnlyOn_*`), first coordinate derivative
   (`coordDeriv_smearedField`), and `L⁴` local bound (`sqLocL4_le_of_bound`).
2. **Exact block derivative expansion (`HitAssignValid`, `iterCoordDeriv_obsBlockW_eq_sum`):**
   for any list `zs` of sites in block `B` and test functions `fs : Fin p → ↥Ω₀ → ℝ` supported
   on `B`, expands `iterCoordDeriv zs (obsBlockW B fs)` as a sum over injective hit assignments
   `hit : Fin zs.length → Option (Fin p)` separating linear-observable hits from bulk derivatives.
3. **Combinatorial and bulk-slot helpers (`prod_factorial_le_factorial_sum`,
   `three_mul_add_pow_le`, `bulkSlotList`, `bulkSlotPos`):**
   elementary factorial, leg-count, and bulk-slot indexing lemmas for the unified block bound.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Smeared Linear-Product Observables -/

/-- Discrete smeared field `δ² ∑_{x ∈ Ω₀} f(x) φ(x)` at lattice spacing `δ = 1 / M`. -/
def smearedField (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) (f : ↥(unionUnitSquares M Λ₀) → ℝ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥(unionUnitSquares M Λ₀), f x * φ x

/-- Product of `p` smeared fields `∏_{r : Fin p} smearedField (fs r) φ`. -/
def smearedProd (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) {p : ℕ}
    (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  ∏ r : Fin p, smearedField M Λ₀ (fs r) φ

/-- Combined observable-and-bulk block weight `smearedProd fs φ * blockBulkW B φ`. -/
def obsBlockW (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (B : Finset (ℤ × ℤ)) {p : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  smearedProd M Λ₀ fs φ * blockBulkW M m Λ₀ lam B φ

theorem isSmoothPoly_smearedField (M : ℕ) (Λ₀ : Finset (ℤ × ℤ))
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) :
    IsSmoothPoly (smearedField M Λ₀ f) :=
  (IsSmoothPoly.finsetSum Finset.univ fun x _ =>
    (by simpa [wickPoly] using isSmoothPoly_wickPoly_eval 1 0 x :
      IsSmoothPoly (fun φ : ↥(unionUnitSquares M Λ₀) → ℝ => φ x)).const_mul (f x)).const_mul _

theorem isSmoothPoly_smearedProd (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) {p : ℕ}
    (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ) :
    IsSmoothPoly (smearedProd M Λ₀ fs) :=
  IsSmoothPoly.finsetProd Finset.univ fun r _ => isSmoothPoly_smearedField M Λ₀ (fs r)

theorem isSmoothPoly_obsBlockW (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (B : Finset (ℤ × ℤ)) {p : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ) :
    IsSmoothPoly (obsBlockW M m Λ₀ lam B fs) :=
  (isSmoothPoly_smearedProd M Λ₀ fs).mul (isSmoothPoly_blockBulkW M m Λ₀ hlam B)

theorem dependsOnlyOn_smearedField {M : ℕ} {Λ₀ B : Finset (ℤ × ℤ)}
    {f : ↥(unionUnitSquares M Λ₀) → ℝ} (hsupp : ∀ x, sqOf M x.1 ∉ B → f x = 0) :
    DependsOnlyOn M Λ₀ B (smearedField M Λ₀ f) := fun φ ψ h => by
  unfold smearedField; congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : sqOf M x.1 ∈ B
  · rw [h x hx]
  · rw [hsupp x hx, zero_mul, zero_mul]

theorem dependsOnlyOn_smearedProd {M : ℕ} {Λ₀ B : Finset (ℤ × ℤ)} {p : ℕ}
    {fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ}
    (hsupp : ∀ r x, sqOf M x.1 ∉ B → fs r x = 0) :
    DependsOnlyOn M Λ₀ B (smearedProd M Λ₀ fs) := fun φ ψ h => by
  unfold smearedProd
  exact Finset.prod_congr rfl fun r _ => dependsOnlyOn_smearedField (hsupp r) φ ψ h

theorem dependsOnlyOn_obsBlockW {M : ℕ} {m : ℝ} {Λ₀ B : Finset (ℤ × ℤ)} {lam : ℝ} {p : ℕ}
    {fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ}
    (hsupp : ∀ r x, sqOf M x.1 ∉ B → fs r x = 0) :
    DependsOnlyOn M Λ₀ B (obsBlockW M m Λ₀ lam B fs) := fun φ ψ h => by
  unfold obsBlockW
  rw [dependsOnlyOn_smearedProd hsupp φ ψ h, dependsOnlyOn_blockBulkW M m Λ₀ lam B φ ψ h]

theorem coordDeriv_smearedField (M : ℕ) (Λ₀ : Finset (ℤ × ℤ))
    (f : ↥(unionUnitSquares M Λ₀) → ℝ)
    (z : ↥(unionUnitSquares M Λ₀)) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    coordDeriv z (smearedField M Λ₀ f) φ = ((M : ℝ)⁻¹) ^ 2 * f z := by
  let L : (↥(unionUnitSquares M Λ₀) → ℝ) →L[ℝ] ℝ :=
    ((M : ℝ)⁻¹) ^ 2 • ∑ x : ↥(unionUnitSquares M Λ₀), f x • ContinuousLinearMap.proj (R := ℝ) x
  have hEq : smearedField M Λ₀ f = L := funext fun ψ => by
    simp [L, smearedField, smul_eq_mul]
  unfold coordDeriv; rw [hEq, L.fderiv]
  simp only [L, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · simp
  · intro x _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- Uniform `L⁴` local bound on any unit square `Δ ∈ Λ₀` for a bounded test function. -/
theorem sqLocL4_le_of_bound {M : ℕ} (hM : 1 ≤ M) {Λ₀ : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀)
    {f : ↥(unionUnitSquares M Λ₀) → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf) (hb : ∀ x, |f x| ≤ Mf) :
    sqLocL4 M Λ₀ Δ f ≤ Mf := by
  unfold sqLocL4
  have : IsProbabilityMeasure (sqUnifMeasure M Λ₀ Δ) := isProbabilityMeasure_sqUnifMeasure hM hΔ
  have hsum : ∫ x, |f x| ^ 4 ∂sqUnifMeasure M Λ₀ Δ ≤ Mf ^ 4 := by
    calc ∫ x, |f x| ^ 4 ∂sqUnifMeasure M Λ₀ Δ
        ≤ ∫ _x, Mf ^ 4 ∂sqUnifMeasure M Λ₀ Δ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) 4)
            (integrable_const _) (Eventually.of_forall fun x => pow_le_pow_left₀ (abs_nonneg _) (hb x) 4)
      _ = Mf ^ 4 := by simp
  calc (∫ x, |f x| ^ 4 ∂sqUnifMeasure M Λ₀ Δ) ^ ((1 : ℝ) / 4)
      ≤ (Mf ^ 4) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 4) hsum (by norm_num)
    _ = Mf := by
        rw [show (Mf ^ 4 : ℝ) = Mf ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hMf]
        norm_num

/-! ### 2. Exact Block Derivative Expansion -/

/-- A hit assignment `hit : Fin d → Option (Fin p)` is valid when each linear observable `r : Fin p`
is differentiated by at most one slot. -/
def HitAssignValid {d p : ℕ} (hit : Fin d → Option (Fin p)) : Prop :=
  ∀ a b r, hit a = some r → hit b = some r → a = b

instance instDecidableHitAssignValid {d p : ℕ} (hit : Fin d → Option (Fin p)) :
    Decidable (HitAssignValid hit) := by
  unfold HitAssignValid; infer_instance

theorem hitAssignValid_snoc_none {d p : ℕ} {hit : Fin d → Option (Fin p)} :
    HitAssignValid (Fin.snoc (α := fun _ => Option (Fin p)) hit none) ↔ HitAssignValid hit := by
  constructor
  · intro h a b r ha hb
    have := h a.castSucc b.castSucc r (by simpa using ha) (by simpa using hb)
    exact Fin.castSucc_inj.mp this
  · intro h a b r ha hb
    revert ha hb
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro ha hb
    · rfl
    · rw [Fin.snoc_last] at ha; cases ha
    · rw [Fin.snoc_last] at hb; cases hb
    · rw [Fin.snoc_castSucc] at ha hb; exact congrArg Fin.castSucc (h a' b' r ha hb)

theorem hitAssignValid_snoc_some {d p : ℕ} {hit : Fin d → Option (Fin p)} {r₀ : Fin p} :
    HitAssignValid (Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀)) ↔
      HitAssignValid hit ∧ ¬ ∃ a : Fin d, hit a = some r₀ := by
  constructor
  · intro h
    refine ⟨fun a b r ha hb => Fin.castSucc_inj.mp (h a.castSucc b.castSucc r (by simpa using ha) (by simpa using hb)), ?_⟩
    rintro ⟨a, ha⟩
    have := h a.castSucc (Fin.last d) r₀ (by simpa using ha) (by simp)
    exact Fin.castSucc_ne_last a this
  · rintro ⟨h, hnot⟩ a b r ha hb
    revert ha hb
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro ha hb
    · rfl
    · rw [Fin.snoc_last] at ha; rw [Fin.snoc_castSucc] at hb
      cases ha; exact absurd ⟨b', hb⟩ hnot
    · rw [Fin.snoc_castSucc] at ha; rw [Fin.snoc_last] at hb
      cases hb; exact absurd ⟨a', ha⟩ hnot
    · rw [Fin.snoc_castSucc] at ha hb; exact congrArg Fin.castSucc (h a' b' r ha hb)

private theorem exists_snoc_none_iff {d p : ℕ} (hit : Fin d → Option (Fin p)) (r : Fin p) :
    (∃ a : Fin (d + 1), Fin.snoc (α := fun _ => Option (Fin p)) hit none a = some r) ↔
      ∃ a : Fin d, hit a = some r := by
  constructor
  · rintro ⟨a, ha⟩
    refine Fin.lastCases ?_ (fun a' => ?_) a ha
    · intro h; rw [Fin.snoc_last] at h; cases h
    · intro h; rw [Fin.snoc_castSucc] at h; exact ⟨a', h⟩
  · rintro ⟨a, ha⟩; exact ⟨a.castSucc, by simpa using ha⟩

private theorem exists_snoc_some_iff {d p : ℕ} (hit : Fin d → Option (Fin p)) (r₀ r : Fin p) :
    (∃ a : Fin (d + 1), Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀) a = some r) ↔
      r = r₀ ∨ ∃ a : Fin d, hit a = some r := by
  constructor
  · rintro ⟨a, ha⟩
    refine Fin.lastCases ?_ (fun a' => ?_) a ha
    · intro h; rw [Fin.snoc_last] at h; cases h; exact Or.inl rfl
    · intro h; rw [Fin.snoc_castSucc] at h; exact Or.inr ⟨a', h⟩
  · rintro (rfl | ⟨a, ha⟩)
    · exact ⟨Fin.last d, by simp⟩
    · exact ⟨a.castSucc, by simpa using ha⟩

private theorem bulkFilter_snoc_aux {α : Type*} {p : ℕ}
    (zs : List α) (z : α) (hit : Fin zs.length → Option (Fin p)) (opt : Option (Fin p))
    (hlen : (zs ++ [z]).length = zs.length + 1) (P : α → Prop) [DecidablePred P] :
    ((List.finRange (zs ++ [z]).length).filter
      (fun a => decide (Fin.snoc (α := fun _ => Option (Fin p)) hit opt (a.cast hlen) = none ∧
        P ((zs ++ [z]).get a)))).map (fun a => (zs ++ [z]).get a) =
    (((List.finRange zs.length).filter (fun a => decide (hit a = none ∧ P (zs.get a)))).map
      (fun a => zs.get a)) ++ (if opt = none ∧ P z then [z] else []) := by
  have hfr : List.finRange (zs ++ [z]).length =
      (List.finRange zs.length).map (fun a : Fin zs.length => a.castSucc.cast hlen.symm) ++
      [(Fin.last zs.length).cast hlen.symm] := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    by_cases hlt : i < zs.length
    · rw [List.getElem_append_left (by simpa using hlt)]
      simp
    · have hi_eq : i = zs.length := by simp at hi1; omega
      subst hi_eq
      rw [List.getElem_append_right (by simp)]
      simp [Fin.ext_iff]
  rw [hfr, List.filter_append, List.map_append]
  congr 1
  · rw [List.filter_map, List.map_map]
    have hcomp1 : ((fun a : Fin (zs ++ [z]).length =>
        decide (Fin.snoc (α := fun _ => Option (Fin p)) hit opt (a.cast hlen) = none ∧
          P ((zs ++ [z]).get a))) ∘
        fun a : Fin zs.length => a.castSucc.cast hlen.symm) =
        fun a : Fin zs.length => decide (hit a = none ∧ P (zs.get a)) := funext fun a => by
      simp only [Function.comp_apply]
      have hcast : (a.castSucc.cast hlen.symm).cast hlen = a.castSucc := by ext; rfl
      have hget : (zs ++ [z]).get (a.castSucc.cast hlen.symm) = zs.get a := by
        simp [List.getElem_append_left a.isLt]
      rw [hcast, Fin.snoc_castSucc, hget]
    rw [hcomp1]
    refine List.map_congr_left fun a _ => ?_
    simp [List.getElem_append_left a.isLt]
  · have hget_last : (zs ++ [z]).get ((Fin.last zs.length).cast hlen.symm) = z := by
      simp [List.getElem_append_right]
    have hcast_last : ((Fin.last zs.length).cast hlen.symm).cast hlen = Fin.last zs.length := by
      ext; rfl
    by_cases hc : opt = none ∧ P z
    · rw [if_pos hc, List.filter_cons_of_pos, List.filter_nil, List.map_cons, List.map_nil, hget_last]
      rw [hcast_last, Fin.snoc_last, hget_last]; simp [hc]
    · rw [if_neg hc, List.filter_cons_of_neg, List.filter_nil, List.map_nil]
      rw [hcast_last, Fin.snoc_last, hget_last]; simp [hc]

/-- **Exact Block Derivative Expansion (`iterCoordDeriv_obsBlockW_eq_sum`):**
for any list `zs` of sites in `B` and test functions `fs : Fin p → ↥Ω₀ → ℝ`,
expands `iterCoordDeriv zs (obsBlockW B fs)` over injective hit assignments `hit`. -/
theorem iterCoordDeriv_obsBlockW_eq_sum {M : ℕ} {m : ℝ} {Λ₀ B : Finset (ℤ × ℤ)}
    {lam : ℝ} (hlam : 0 ≤ lam) {p : ℕ}
    (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ) :
    ∀ (zs : List ↥(unionUnitSquares M Λ₀)),
      (∀ z ∈ zs, sqOf M z.1 ∈ B) →
      ∀ φ : ↥(unionUnitSquares M Λ₀) → ℝ,
        iterCoordDeriv zs (obsBlockW M m Λ₀ lam B fs) φ =
          ∑ hit : Fin zs.length → Option (Fin p),
            if HitAssignValid hit then
              (∏ r : Fin p,
                if h : ∃ a : Fin zs.length, hit a = some r then
                  ((M : ℝ)⁻¹) ^ 2 * fs r (zs.get h.choose)
                else
                  smearedField M Λ₀ (fs r) φ) *
              ∏ Δ ∈ B, iterCoordDeriv
                (((List.finRange zs.length).filter (fun a => hit a = none ∧ sqOf M (zs.get a).1 = Δ)).map
                  (fun a => zs.get a))
                (bulkW M m Λ₀ lam Δ) φ
            else 0 := by
  intro zs
  induction zs using List.reverseRecOn with
  | nil =>
    intro _ φ
    have huniq : (Finset.univ : Finset (Fin 0 → Option (Fin p))) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [huniq, Finset.sum_singleton]
    have hval : HitAssignValid (Fin.elim0 : Fin 0 → Option (Fin p)) := fun a => Fin.elim0 a
    rw [if_pos hval]
    have h1 : (∏ r : Fin p,
        if h : ∃ a : Fin ([] : List ↥(unionUnitSquares M Λ₀)).length,
            (Fin.elim0 : Fin ([] : List ↥(unionUnitSquares M Λ₀)).length → Option (Fin p)) a = some r then
          ((M : ℝ)⁻¹) ^ 2 * fs r (([] : List _).get h.choose)
        else smearedField M Λ₀ (fs r) φ) = smearedProd M Λ₀ fs φ :=
      Finset.prod_congr rfl fun r _ => by rw [dif_neg (by rintro ⟨a, _⟩; exact Fin.elim0 a)]
    rw [h1]
    simp [iterCoordDeriv, obsBlockW, blockBulkW]
  | append_singleton zs z ih =>
    intro hzs φ
    have hzs' : ∀ w ∈ zs, sqOf M w.1 ∈ B := fun w hw => hzs w (List.mem_append_left _ hw)
    have hzB : sqOf M z.1 ∈ B := hzs z (List.mem_append_right _ (List.mem_singleton_self z))
    let F_term : (Fin zs.length → Option (Fin p)) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ := fun hit ψ =>
      ∏ r : Fin p,
        if h : ∃ a : Fin zs.length, hit a = some r then
          ((M : ℝ)⁻¹) ^ 2 * fs r (zs.get h.choose)
        else smearedField M Λ₀ (fs r) ψ
    let W_term : (Fin zs.length → Option (Fin p)) → ℤ × ℤ → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ := fun hit Δ ψ =>
      iterCoordDeriv
        (((List.finRange zs.length).filter (fun a => hit a = none ∧ sqOf M (zs.get a).1 = Δ)).map
          (fun a => zs.get a))
        (bulkW M m Λ₀ lam Δ) ψ
    have hF_sp : ∀ hit, IsSmoothPoly (F_term hit) := fun hit =>
      IsSmoothPoly.finsetProd Finset.univ fun r _ => by
        by_cases h : ∃ a : Fin zs.length, hit a = some r
        · simp_rw [dif_pos h]; exact isSmoothPoly_const _
        · simp_rw [dif_neg h]; exact isSmoothPoly_smearedField M Λ₀ (fs r)
    have hW_sp : ∀ hit Δ, IsSmoothPoly (W_term hit Δ) := fun hit Δ =>
      (isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam Δ).iterDeriv _
    have hW_dep : ∀ hit Δ, DependsOnlyOn M Λ₀ {Δ} (W_term hit Δ) := fun hit Δ =>
      (dependsOnlyOn_exp_neg_sqActionHD M m Λ₀ lam Δ).iterDeriv
        (isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam Δ) _
    rw [iterCoordDeriv_append]
    change coordDeriv z (iterCoordDeriv zs (obsBlockW M m Λ₀ lam B fs)) φ = _
    rw [show iterCoordDeriv zs (obsBlockW M m Λ₀ lam B fs) =
        fun ψ => ∑ hit : Fin zs.length → Option (Fin p),
          if HitAssignValid hit then F_term hit ψ * ∏ Δ ∈ B, W_term hit Δ ψ else 0 from
      funext fun ψ => ih hzs' ψ]
    rw [coordDeriv_finsetSum Finset.univ
      (F := fun hit ψ => if HitAssignValid hit then F_term hit ψ * ∏ Δ ∈ B, W_term hit Δ ψ else 0)
      (i := z) (φ := φ)
      (fun hit _ => by
        by_cases hv : HitAssignValid hit
        · simp_rw [if_pos hv]
          exact (((hF_sp hit).mul (IsSmoothPoly.finsetProd B fun Δ _ => hW_sp hit Δ)).contDiff 1).differentiable
            (by decide) φ
        · simp_rw [if_neg hv]; exact differentiableAt_const 0)]
    -- Re-index RHS via `(Fin.init, · (Fin.last zs.length))`
    have hlen : (zs ++ [z]).length = zs.length + 1 := by simp
    let eHit : (Fin (zs ++ [z]).length → Option (Fin p)) ≃
        (Fin zs.length → Option (Fin p)) × Option (Fin p) :=
      (Equiv.arrowCongr (finCongr hlen) (Equiv.refl _)).trans
        { toFun := fun f => (Fin.init f, f (Fin.last zs.length))
          invFun := fun q => Fin.snoc (α := fun _ => Option (Fin p)) q.1 q.2
          left_inv := fun f => Fin.snoc_init_self f
          right_inv := fun ⟨g, o⟩ => Prod.ext (by simp) (by simp) }
    let G_rhs : (Fin (zs ++ [z]).length → Option (Fin p)) → ℝ := fun hit' =>
      if HitAssignValid hit' then
        (∏ r : Fin p,
          if h : ∃ a : Fin (zs ++ [z]).length, hit' a = some r then
            ((M : ℝ)⁻¹) ^ 2 * fs r ((zs ++ [z]).get h.choose)
          else smearedField M Λ₀ (fs r) φ) *
        ∏ Δ ∈ B, iterCoordDeriv
          (((List.finRange (zs ++ [z]).length).filter
            (fun a => decide (hit' a = none ∧ sqOf M ((zs ++ [z]).get a).1 = Δ))).map
            (fun a => (zs ++ [z]).get a))
          (bulkW M m Λ₀ lam Δ) φ
      else 0
    rw [show (∑ hit : Fin (zs ++ [z]).length → Option (Fin p), G_rhs hit) =
        ∑ q : (Fin zs.length → Option (Fin p)) × Option (Fin p),
          G_rhs (fun a => Fin.snoc (α := fun _ => Option (Fin p)) q.1 q.2 (a.cast hlen)) from
      Fintype.sum_equiv eHit _ _ fun f => by
        have hf : (fun a : Fin (zs ++ [z]).length =>
            Fin.snoc (α := fun _ => Option (Fin p)) (eHit f).1 (eHit f).2 (a.cast hlen)) = f :=
          funext fun a => by
            have := congrFun (eHit.left_inv f) a
            simpa [eHit] using this
        exact congrArg G_rhs hf.symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun hit _ => ?_
    rw [Fintype.sum_option]
    dsimp only [G_rhs]
    by_cases hv : HitAssignValid hit
    · simp_rw [if_pos hv]
      rw [coordDeriv_mul
        (((hF_sp hit).contDiff 1).differentiable (by decide) φ)
        (((IsSmoothPoly.finsetProd B fun Δ _ => hW_sp hit Δ).contDiff 1).differentiable (by decide) φ) z]
      rw [add_comm]
      congr 1
      · -- `opt = none`: derivative hits `∏ Δ ∈ B, W_term hit Δ`
        have hv' : HitAssignValid (fun a : Fin (zs ++ [z]).length =>
            Fin.snoc (α := fun _ => Option (Fin p)) hit none (a.cast hlen)) := by
          intro a b r ha hb
          have := (hitAssignValid_snoc_none.mpr hv) (a.cast hlen) (b.cast hlen) r ha hb
          exact Fin.ext (by simpa [Fin.ext_iff] using this)
        rw [if_pos hv']
        have hF_eq : (∏ r : Fin p,
            if h : ∃ a : Fin (zs ++ [z]).length,
                Fin.snoc (α := fun _ => Option (Fin p)) hit none (a.cast hlen) = some r then
              ((M : ℝ)⁻¹) ^ 2 * fs r ((zs ++ [z]).get h.choose)
            else smearedField M Λ₀ (fs r) φ) = F_term hit φ :=
          Finset.prod_congr rfl fun r _ => by
            by_cases hr : ∃ a : Fin zs.length, hit a = some r
            · have hr' : ∃ a : Fin (zs ++ [z]).length,
                  Fin.snoc (α := fun _ => Option (Fin p)) hit none (a.cast hlen) = some r := by
                obtain ⟨a, ha⟩ := hr; exact ⟨a.castSucc.cast hlen.symm, by simpa using ha⟩
              rw [dif_pos hr', dif_pos hr]
              have hch : hr'.choose = hr.choose.castSucc.cast hlen.symm :=
                hv' _ _ r hr'.choose_spec (by simpa using hr.choose_spec)
              rw [hch]; simp [List.getElem_append_left hr.choose.isLt]
            · have hr' : ¬ ∃ a : Fin (zs ++ [z]).length,
                  Fin.snoc (α := fun _ => Option (Fin p)) hit none (a.cast hlen) = some r := by
                rintro ⟨a, ha⟩; exact hr ((exists_snoc_none_iff hit r).mp ⟨a.cast hlen, ha⟩)
              rw [dif_neg hr', dif_neg hr]
        rw [hF_eq]; congr 1
        rw [coordDeriv_finsetProd B (f := fun Δ ψ => W_term hit Δ ψ) z φ
          (fun Δ _ => ((hW_sp hit Δ).contDiff 1).differentiable (by decide) φ)]
        rw [Finset.sum_eq_single (sqOf M z.1)]
        · rw [← Finset.mul_prod_erase B _ hzB]
          congr 1
          · rw [bulkFilter_snoc_aux zs z hit none hlen (fun x => sqOf M x.1 = sqOf M z.1),
              if_pos ⟨rfl, rfl⟩, iterCoordDeriv_append]; rfl
          · refine Finset.prod_congr rfl fun Δ hΔ => ?_
            have hne : sqOf M z.1 ≠ Δ := (Finset.mem_erase.mp hΔ).1.symm
            rw [bulkFilter_snoc_aux zs z hit none hlen (fun x => sqOf M x.1 = Δ),
              if_neg (fun h => hne h.2), List.append_nil]
        · intro Δ _ hne
          rw [coordDeriv_eq_zero_of_not_mem_support
            (((hW_sp hit Δ).contDiff 1).differentiable (by decide)) (hW_dep hit Δ)
            (x := z) (by simp [Ne.symm hne]) φ, zero_mul]
        · intro h; exact absurd hzB h
      · -- `opt = some r₀`: derivative hits `F_term hit`
        rw [coordDeriv_finsetProd Finset.univ
          (f := fun r ψ => if h : ∃ a : Fin zs.length, hit a = some r then
            ((M : ℝ)⁻¹) ^ 2 * fs r (zs.get h.choose) else smearedField M Λ₀ (fs r) ψ) z φ
          (fun r _ => by
            by_cases hr : ∃ a : Fin zs.length, hit a = some r
            · simp_rw [dif_pos hr]; exact differentiableAt_const _
            · simp_rw [dif_neg hr]
              exact ((isSmoothPoly_smearedField M Λ₀ (fs r)).contDiff 1).differentiable (by decide) φ)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        by_cases hr₀ : ∃ a : Fin zs.length, hit a = some r₀
        · have hv' : ¬ HitAssignValid (fun a : Fin (zs ++ [z]).length =>
              Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀) (a.cast hlen)) := by
            intro h
            have h' : HitAssignValid (Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀)) := fun a b r ha hb => by
              have := h (a.cast hlen.symm) (b.cast hlen.symm) r (by simpa using ha) (by simpa using hb)
              exact Fin.ext (by simpa [Fin.ext_iff] using this)
            exact (hitAssignValid_snoc_some.mp h').2 hr₀
          rw [if_neg hv']
          simp_rw [dif_pos hr₀]
          rw [coordDeriv_const, zero_mul, zero_mul]
        · have hv' : HitAssignValid (fun a : Fin (zs ++ [z]).length =>
              Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀) (a.cast hlen)) := by
            intro a b r ha hb
            have := (hitAssignValid_snoc_some.mpr ⟨hv, hr₀⟩) (a.cast hlen) (b.cast hlen) r ha hb
            exact Fin.ext (by simpa [Fin.ext_iff] using this)
          rw [if_pos hv']
          have hW_eq : (∏ Δ ∈ B, iterCoordDeriv
              (((List.finRange (zs ++ [z]).length).filter
                (fun a => decide (Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀) (a.cast hlen) = none ∧
                  sqOf M ((zs ++ [z]).get a).1 = Δ))).map
                (fun a => (zs ++ [z]).get a)) (bulkW M m Λ₀ lam Δ) φ) =
              ∏ Δ ∈ B, W_term hit Δ φ := Finset.prod_congr rfl fun Δ _ => by
            rw [bulkFilter_snoc_aux zs z hit (some r₀) hlen (fun x => sqOf M x.1 = Δ),
              if_neg (by simp), List.append_nil]
          rw [hW_eq]; congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          congr 1
          · simp_rw [dif_neg hr₀]
            have hr₀' : ∃ a : Fin (zs ++ [z]).length,
                Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀) (a.cast hlen) = some r₀ :=
              ⟨(Fin.last zs.length).cast hlen.symm, by simp⟩
            rw [dif_pos hr₀', coordDeriv_smearedField]
            have hch : hr₀'.choose = (Fin.last zs.length).cast hlen.symm :=
              hv' _ _ r₀ hr₀'.choose_spec (by simp)
            rw [hch]; simp [List.getElem_append_right]
          · refine Finset.prod_congr rfl fun r hr_er => ?_
            have hne : r ≠ r₀ := (Finset.mem_erase.mp hr_er).1
            by_cases hr : ∃ a : Fin zs.length, hit a = some r
            · have hr' : ∃ a : Fin (zs ++ [z]).length,
                  Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀) (a.cast hlen) = some r := by
                obtain ⟨a, ha⟩ := hr; exact ⟨a.castSucc.cast hlen.symm, by simpa using ha⟩
              rw [dif_pos hr, dif_pos hr']
              have hch : hr'.choose = hr.choose.castSucc.cast hlen.symm :=
                hv' _ _ r hr'.choose_spec (by simpa using hr.choose_spec)
              rw [hch]; simp [List.getElem_append_left hr.choose.isLt]
            · have hr' : ¬ ∃ a : Fin (zs ++ [z]).length,
                  Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀) (a.cast hlen) = some r := by
                rintro ⟨a, ha⟩
                rcases (exists_snoc_some_iff hit r₀ r).mp ⟨a.cast hlen, ha⟩ with rfl | h
                · exact hne rfl
                · exact hr h
              rw [dif_neg hr, dif_neg hr']
    · simp_rw [if_neg hv]; rw [coordDeriv_const]
      have hnone : ¬ HitAssignValid (fun a : Fin (zs ++ [z]).length =>
          Fin.snoc (α := fun _ => Option (Fin p)) hit none (a.cast hlen)) := by
        intro h; apply hv
        exact hitAssignValid_snoc_none.mp fun a b r ha hb => by
          have := h (a.cast hlen.symm) (b.cast hlen.symm) r (by simpa using ha) (by simpa using hb)
          exact Fin.ext (by simpa [Fin.ext_iff] using this)
      have hsome : ∀ r₀ : Fin p,
          ¬ HitAssignValid (fun a : Fin (zs ++ [z]).length =>
            Fin.snoc (α := fun _ => Option (Fin p)) hit (some r₀) (a.cast hlen)) := fun r₀ h => by
        apply hv
        exact (hitAssignValid_snoc_some.mp fun a b r ha hb => by
          have := h (a.cast hlen.symm) (b.cast hlen.symm) r (by simpa using ha) (by simpa using hb)
          exact Fin.ext (by simpa [Fin.ext_iff] using this)).1
      rw [if_neg hnone, zero_add]
      exact (Finset.sum_eq_zero fun r₀ _ => if_neg (hsome r₀)).symm

/-! ### 3. Combinatorial Helpers -/

theorem prod_factorial_le_factorial_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, Nat.factorial (f i)) ≤ Nat.factorial (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

theorem nat_pow_le_pow_mul_exp (d p : ℕ) :
    (d : ℝ) ^ p ≤ (p : ℝ) ^ p * Real.exp (d : ℝ) := by
  by_cases hp : p = 0
  · subst hp; simp [Real.one_le_exp (Nat.cast_nonneg d)]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
    have h1 : (d : ℝ) / (p : ℝ) ≤ Real.exp ((d : ℝ) / (p : ℝ)) := by
      linarith [Real.add_one_le_exp ((d : ℝ) / (p : ℝ))]
    have h2 : ((d : ℝ) / (p : ℝ)) ^ p ≤ Real.exp (d : ℝ) := by
      calc ((d : ℝ) / (p : ℝ)) ^ p
          ≤ (Real.exp ((d : ℝ) / (p : ℝ))) ^ p := pow_le_pow_left₀ (by positivity) h1 p
        _ = Real.exp ((p : ℝ) * ((d : ℝ) / (p : ℝ))) := (Real.exp_nat_mul _ p).symm
        _ = Real.exp (d : ℝ) := by congr 1; field_simp [hp_pos.ne']
    rw [div_pow, div_le_iff₀ (pow_pos hp_pos p)] at h2
    linarith

theorem three_mul_add_pow_le (d p : ℕ) :
    ((3 * d + p : ℕ) : ℝ) ^ (3 * d + p) ≤
      (((3 + p) * (p + 1) : ℕ) : ℝ) ^ p * (Real.exp 1 * ((3 + p : ℕ) : ℝ) * (d : ℝ)) ^ (3 * d) := by
  by_cases hd : d = 0
  · subst hd; simp only [mul_zero, zero_add, pow_zero, mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by nlinarith : p ≤ (3 + p) * (p + 1))) p
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    have hsum : ((3 * d + p : ℕ) : ℝ) ≤ ((3 + p : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast (by nlinarith : 3 * d + p ≤ (3 + p) * d)
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsum (3 * d)
    have h2 : ((3 * d + p : ℕ) : ℝ) ^ p ≤ (((3 + p) * (p + 1) : ℕ) : ℝ) ^ p * (Real.exp 1) ^ (3 * d) := by
      have hp1 : (p : ℝ) ^ p ≤ ((p + 1 : ℕ) : ℝ) ^ p :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ p) p
      have hexp : Real.exp (d : ℝ) ≤ (Real.exp 1) ^ (3 * d) := by
        rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr (by exact_mod_cast (by omega : d ≤ 3 * d))
      calc ((3 * d + p : ℕ) : ℝ) ^ p ≤ (((3 + p : ℕ) : ℝ) * (d : ℝ)) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg _) hsum p
        _ = ((3 + p : ℕ) : ℝ) ^ p * (d : ℝ) ^ p := mul_pow _ _ p
        _ ≤ ((3 + p : ℕ) : ℝ) ^ p * ((p : ℝ) ^ p * Real.exp (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (nat_pow_le_pow_mul_exp d p) (pow_nonneg (Nat.cast_nonneg _) p)
        _ ≤ ((3 + p : ℕ) : ℝ) ^ p * (((p + 1 : ℕ) : ℝ) ^ p * (Real.exp 1) ^ (3 * d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hp1 hexp (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg _) p))
              (pow_nonneg (Nat.cast_nonneg _) p)
        _ = (((3 + p) * (p + 1) : ℕ) : ℝ) ^ p * (Real.exp 1) ^ (3 * d) := by rw [Nat.cast_mul, mul_pow]; ring
    rw [pow_add]
    exact (mul_le_mul h1 h2 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)).trans_eq
      (by rw [mul_pow, mul_pow]; ring)

/-! ### 4. Bulk-Slot Indexing Helpers -/

/-- List of slot indices `a : Fin d` assigned to bulk derivatives (`hit a = none`) in square `Δ`. -/
def bulkSlotList {d p : ℕ} {B : Finset (ℤ × ℤ)} (sq : Fin d → ↥B)
    (hit : Fin d → Option (Fin p)) (Δ : ↥B) : List (Fin d) :=
  (List.finRange d).filter fun a => decide (hit a = none ∧ sq a = Δ)

theorem bulkSlotList_nodup {d p : ℕ} {B : Finset (ℤ × ℤ)} (sq : Fin d → ↥B)
    (hit : Fin d → Option (Fin p)) (Δ : ↥B) : (bulkSlotList sq hit Δ).Nodup :=
  (List.nodup_finRange d).filter _

theorem mem_bulkSlotList_iff {d p : ℕ} {B : Finset (ℤ × ℤ)} (sq : Fin d → ↥B)
    (hit : Fin d → Option (Fin p)) (Δ : ↥B) (a : Fin d) :
    a ∈ bulkSlotList sq hit Δ ↔ hit a = none ∧ sq a = Δ := by simp [bulkSlotList]

/-- Unique position of a bulk slot `a` inside `bulkSlotList sq hit Δ`. -/
def bulkSlotPos {d p : ℕ} {B : Finset (ℤ × ℤ)} (sq : Fin d → ↥B) (hit : Fin d → Option (Fin p))
    (Δ : ↥B) (a : Fin d) (ha : hit a = none ∧ sq a = Δ) : Fin (bulkSlotList sq hit Δ).length :=
  ⟨(bulkSlotList sq hit Δ).idxOf a, List.idxOf_lt_length_iff.mpr ((mem_bulkSlotList_iff sq hit Δ a).mpr ha)⟩

theorem bulkSlotList_get_pos {d p : ℕ} {B : Finset (ℤ × ℤ)} (sq : Fin d → ↥B)
    (hit : Fin d → Option (Fin p)) (Δ : ↥B) (a : Fin d) (ha : hit a = none ∧ sq a = Δ) :
    (bulkSlotList sq hit Δ).get (bulkSlotPos sq hit Δ a ha) = a := by
  simp [bulkSlotPos, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_bulkSlotList_iff sq hit Δ a).mpr ha))]

theorem bulkSlotPos_get {d p : ℕ} {B : Finset (ℤ × ℤ)} (sq : Fin d → ↥B)
    (hit : Fin d → Option (Fin p)) (Δ : ↥B) (k : Fin (bulkSlotList sq hit Δ).length) :
    let a := (bulkSlotList sq hit Δ).get k
    bulkSlotPos sq hit Δ a ((mem_bulkSlotList_iff sq hit Δ a).mp (List.get_mem _ k)) = k := by
  intro a
  exact (List.Nodup.get_inj_iff (bulkSlotList_nodup sq hit Δ)
    (i := bulkSlotPos sq hit Δ a ((mem_bulkSlotList_iff sq hit Δ a).mp (List.get_mem _ k))) (j := k)).mp
    (bulkSlotList_get_pos sq hit Δ a ((mem_bulkSlotList_iff sq hit Δ a).mp (List.get_mem _ k)))

theorem sum_length_bulkSlotList_le {d p : ℕ} {B : Finset (ℤ × ℤ)} (sq : Fin d → ↥B)
    (hit : Fin d → Option (Fin p)) : (∑ Δ : ↥B, (bulkSlotList sq hit Δ).length) ≤ d := by
  have hcard : ∀ Δ : ↥B, (bulkSlotList sq hit Δ).length =
      (Finset.univ.filter fun a : Fin d => hit a = none ∧ sq a = Δ).card := fun Δ => by
    rw [← List.toFinset_card_of_nodup (bulkSlotList_nodup sq hit Δ)]; congr 1; ext a; simp [mem_bulkSlotList_iff]
  simp_rw [hcard]
  have hpart : (∑ Δ : ↥B, (Finset.univ.filter fun a : Fin d => hit a = none ∧ sq a = Δ).card) =
      (Finset.univ.filter fun a : Fin d => hit a = none).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro Δ₁ _ Δ₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
      intro a h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  rw [hpart]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)

end

end SymmetryPhysics.QFT2D.Phi42D
