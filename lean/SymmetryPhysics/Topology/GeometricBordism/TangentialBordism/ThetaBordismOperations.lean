/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismUnion

/-!
# Abelian Group Operations on Collared `θ`-Bordisms

This file defines the canonical disjoint sum `ThetaSingularManifold.sum` (translating the second
summand along `e₀` to separate images) and proves the existence of collared `θ`-bordisms witnessing
every abelian group law when `2 ≤ n + k` and `n + k + 1 ≤ N`:
- `ThetaBordism.sum`: congruence on disjoint sums.
- `ThetaBordism.empty_sum`, `ThetaBordism.sum_empty`: left and right identities.
- `ThetaBordism.sum_comm`: commutativity by sliding past in coordinate `1`.
- `ThetaBordism.sum_assoc`: associativity.
- `ThetaBordism.sum_neg_empty`: right inverse via the geometric U-turn `uTurnBordismPos`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section SumAndLaws

private theorem exists_sepShift {n k N : ℕ} (hpos : 0 < n + k) {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) :
    ∃ R : ℝ, ∀ x y, (s.e x) ⟨0, hpos⟩ < (t.e y) ⟨0, hpos⟩ + R := by
  let j0 : Fin (n + k) := ⟨0, hpos⟩
  obtain ⟨_, bs, hbs⟩ := exists_compact_bounds (fun x : s.M => (s.e x) j0)
    ((EuclideanSpace.proj j0).continuous.comp s.e_smooth.continuous)
  obtain ⟨at_, _, hat⟩ := exists_compact_bounds (fun y : t.M => (t.e y) j0)
    ((EuclideanSpace.proj j0).continuous.comp t.e_smooth.continuous)
  exact ⟨bs - at_ + 1, fun x y => by linarith [(hbs x).2, (hat y).1]⟩

/-- Separating shift along coordinate `0` so that `s` lies strictly to the left of `t.shift (R • e₀)`. -/
def ThetaSingularManifold.sepShift {n k N : ℕ} (hpos : 0 < n + k) {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) : ℝ :=
  (exists_sepShift hpos s t).choose

lemma ThetaSingularManifold.sepShift_lt {n k N : ℕ} (hpos : 0 < n + k) {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) (x : s.M) (y : t.M) :
    (s.e x) ⟨0, hpos⟩ < (t.e y) ⟨0, hpos⟩ + ThetaSingularManifold.sepShift hpos s t :=
  (exists_sepShift hpos s t).choose_spec x y

/-- Canonical disjoint sum of two `θ`-singular manifolds, shifting `t` along `e₀` by `sepShift`. -/
def ThetaSingularManifold.sum {n k N : ℕ} (hpos : 0 < n + k) {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) : ThetaSingularManifold n k N hN θ X :=
  s.disjointSum (t.shift (ThetaSingularManifold.sepShift hpos s t • EuclideanSpace.single ⟨0, hpos⟩ 1))
    (fun x y h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v ⟨0, hpos⟩) h
      simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at h0
      linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])

private def sumCommDiffeo {n : ℕ} (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂] [IsManifold (𝓡 n) ∞ M₂] :
    Diffeomorph (𝓡 n) (𝓡 n) (M₁ ⊕ M₂) (M₂ ⊕ M₁) ∞ where
  toEquiv := Equiv.sumComm M₁ M₂
  contMDiff_toFun := ContMDiff.inr.sumElim ContMDiff.inl
  contMDiff_invFun := ContMDiff.inr.sumElim ContMDiff.inl

/-- Swap the two summands of a disjoint union via `Equiv.sumComm`. -/
def ThetaBordism.disjointSumSwap {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) (hdisj : ∀ x y, s.e x ≠ t.e y) :
    ThetaBordism hN1 (s.disjointSum t hdisj) (t.disjointSum s (fun y x h => hdisj x y h.symm)) :=
  ThetaBordism.ofDiffeomorph hN1 (sumCommDiffeo s.M t.M)
    (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl)

/-- Slide the second summand of a disjoint sum from `s₂.shift (R₁ • e₀)` to `s₂.shift (R₂ • e₀)`
when `2 ≤ n + k`, passing around `s₁` in coordinate `1`. -/
theorem ThetaBordism.slideSecond {n k N : ℕ} (h2 : 2 ≤ n + k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s₁ s₂ : ThetaSingularManifold n k N hN θ X) (R₁ R₂ : ℝ)
    (hsep₁ : ∀ x₁ x₂, (s₁.e x₁) ⟨0, by omega⟩ ≠ (s₂.e x₂) ⟨0, by omega⟩ + R₁)
    (hsep₂ : ∀ x₁ x₂, (s₁.e x₁) ⟨0, by omega⟩ ≠ (s₂.e x₂) ⟨0, by omega⟩ + R₂) :
    Nonempty (ThetaBordism hN1
      (s₁.disjointSum (s₂.shift (R₁ • EuclideanSpace.single ⟨0, by omega⟩ 1)) (fun x₁ x₂ h => by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v ⟨0, by omega⟩) h
        simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          ↓reduceIte, smul_eq_mul, mul_one] at h0
        exact hsep₁ x₁ x₂ h0))
      (s₁.disjointSum (s₂.shift (R₂ • EuclideanSpace.single ⟨0, by omega⟩ 1)) (fun x₁ x₂ h => by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v ⟨0, by omega⟩) h
        simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          ↓reduceIte, smul_eq_mul, mul_one] at h0
        exact hsep₂ x₁ x₂ h0))) := by
  let j0 : Fin (n + k) := ⟨0, by omega⟩
  let j1 : Fin (n + k) := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have h10 : j1 ≠ j0 := h01.symm
  obtain ⟨_, b₁, hb₁⟩ := exists_compact_bounds (fun x : s₁.M => (s₁.e x) j1)
    ((EuclideanSpace.proj j1).continuous.comp s₁.e_smooth.continuous)
  obtain ⟨a₂, _, ha₂⟩ := exists_compact_bounds (fun x : s₂.M => (s₂.e x) j1)
    ((EuclideanSpace.proj j1).continuous.comp s₂.e_smooth.continuous)
  let Y : ℝ := b₁ - a₂ + 1
  have hY_sep : ∀ x₁ x₂, (s₁.e x₁) j1 ≠ (s₂.e x₂) j1 + Y := fun x₁ x₂ h => by
    dsimp [Y] at h; linarith [(hb₁ x₁).2, (ha₂ x₂).1]
  let t₁ := s₂.shift (R₁ • EuclideanSpace.single j0 1)
  let t₂ := t₁.shift (Y • EuclideanSpace.single j1 1)
  let t₃ := t₂.shift ((R₂ - R₁) • EuclideanSpace.single j0 1)
  let t₄ := t₃.shift ((-Y) • EuclideanSpace.single j1 1)
  obtain ⟨B₁⟩ := ThetaBordism.cylUnionAxisTranslate hN1 s₁ t₁ j1 Y j0 h01 (fun x₁ x₂ => by
    simpa [t₁, ThetaSingularManifold.shift, PiLp.single_apply] using hsep₁ x₁ x₂)
  obtain ⟨B₂⟩ := ThetaBordism.cylUnionAxisTranslate hN1 s₁ t₂ j0 (R₂ - R₁) j1 h10 (fun x₁ x₂ => by
    simpa [t₂, t₁, ThetaSingularManifold.shift, PiLp.single_apply, h10] using hY_sep x₁ x₂)
  obtain ⟨B₃⟩ := ThetaBordism.cylUnionAxisTranslate hN1 s₁ t₃ j1 (-Y) j0 h01 (fun x₁ x₂ h => by
    simp only [t₃, t₂, t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, h01, smul_eq_mul, mul_one, mul_zero, add_zero] at h
    exact hsep₂ x₁ x₂ (by linarith))
  have B_end : ThetaBordism hN1
      (s₁.disjointSum t₄ (fun x₁ x₂ h => by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
        simp only [t₄, t₃, t₂, t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply,
          PiLp.single_apply, ↓reduceIte, h01, smul_eq_mul, mul_one, mul_zero, add_zero] at h0
        exact hsep₂ x₁ x₂ (by linarith)))
      (s₁.disjointSum (s₂.shift (R₂ • EuclideanSpace.single ⟨0, by omega⟩ 1)) (fun x₁ x₂ h => by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v ⟨0, by omega⟩) h
        simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          ↓reduceIte, smul_eq_mul, mul_one] at h0
        exact hsep₂ x₁ x₂ h0)) :=
    ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl (𝓡 n) (s₁.M ⊕ s₂.M) ∞)
      (fun z => by
        cases z with
        | inl x => rfl
        | inr y =>
          change s₂.e y + R₂ • EuclideanSpace.single j0 1 =
            s₂.e y + R₁ • EuclideanSpace.single j0 1 + Y • EuclideanSpace.single j1 1 +
              (R₂ - R₁) • EuclideanSpace.single j0 1 + (-Y) • EuclideanSpace.single j1 1
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl)
  exact ⟨((B₁.trans B₂).trans B₃).trans B_end⟩

/-- Congruence of `θ`-bordism with respect to canonical disjoint sum (`2 ≤ n + k`). -/
theorem ThetaBordism.sum {n k N : ℕ} (h2 : 2 ≤ n + k) {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    {s₁ s₂ t₁ t₂ : ThetaSingularManifold n k N hN θ X}
    (B₁ : ThetaBordism hN1 s₁ t₁) (B₂ : ThetaBordism hN1 s₂ t₂) :
    Nonempty (ThetaBordism hN1 (s₁.sum (by omega) s₂) (t₁.sum (by omega) t₂)) := by
  let hpos : 0 < n + k := by omega
  let j0 : Fin (n + k) := ⟨0, hpos⟩
  let B₁' := B₁.trans (ThetaBordism.cylOfLength hN1 B₂.L B₂.L_pos t₁)
  let B₂' := B₂.trans (ThetaBordism.cylOfLength hN1 B₁.L B₁.L_pos t₂)
  have hL : B₁'.L = B₂'.L := by change B₁.L + B₂.L = B₂.L + B₁.L; ring
  let δ' := min B₁'.δ B₂'.δ
  have hδ'0 : 0 < δ' := lt_min B₁'.δ_pos B₂'.δ_pos
  let C₁ := B₁'.shrinkDelta δ' hδ'0 (min_le_left _ _)
  let C₂ := B₂'.shrinkDelta δ' hδ'0 (min_le_right _ _)
  obtain ⟨_, b₁, hb₁⟩ := C₁.exists_coord_bounds j0
  obtain ⟨a₂, _, ha₂⟩ := C₂.exists_coord_bounds j0
  obtain ⟨_, bs₁, hbs₁⟩ := exists_compact_bounds (fun x : s₁.M => (s₁.e x) j0)
    ((EuclideanSpace.proj j0).continuous.comp s₁.e_smooth.continuous)
  obtain ⟨as₂, _, has₂⟩ := exists_compact_bounds (fun x : s₂.M => (s₂.e x) j0)
    ((EuclideanSpace.proj j0).continuous.comp s₂.e_smooth.continuous)
  obtain ⟨_, bt₁, hbt₁⟩ := exists_compact_bounds (fun y : t₁.M => (t₁.e y) j0)
    ((EuclideanSpace.proj j0).continuous.comp t₁.e_smooth.continuous)
  obtain ⟨at₂, _, hat₂⟩ := exists_compact_bounds (fun y : t₂.M => (t₂.e y) j0)
    ((EuclideanSpace.proj j0).continuous.comp t₂.e_smooth.continuous)
  let R : ℝ := max (b₁ - a₂) (max (bs₁ - as₂) (bt₁ - at₂)) + 1
  have hRU : ∀ z₁ z₂, (C₁.E z₁) j0.castSucc < (C₂.E z₂) j0.castSucc + R := fun z₁ z₂ => by
    dsimp [R]; linarith [(hb₁ z₁).2, (ha₂ z₂).1, le_max_left (b₁ - a₂) (max (bs₁ - as₂) (bt₁ - at₂))]
  have hRs : ∀ x₁ x₂, (s₁.e x₁) j0 < (s₂.e x₂) j0 + R := fun x₁ x₂ => by
    dsimp [R]; linarith [(hbs₁ x₁).2, (has₂ x₂).1, (le_max_left (bs₁ - as₂) (bt₁ - at₂)).trans (le_max_right (b₁ - a₂) _)]
  have hRt : ∀ y₁ y₂, (t₁.e y₁) j0 < (t₂.e y₂) j0 + R := fun y₁ y₂ => by
    dsimp [R]; linarith [(hbt₁ y₁).2, (hat₂ y₂).1, (le_max_right (bs₁ - as₂) (bt₁ - at₂)).trans (le_max_right (b₁ - a₂) _)]
  let C₂s := C₂.shift (R • EuclideanSpace.single j0 1)
  have Bmid : ThetaBordism hN1 _ _ := ThetaBordism.disjointUnionSame C₁ C₂s hL rfl
    (fun z₁ z₂ h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v j0.castSucc) h
      simp only [C₂s, ThetaBordism.shift, PiLp.add_apply, padLastZero, snocVec_castSucc,
        PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0
      linarith [hRU z₁ z₂])
    (fun x₁ x₂ h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
      simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at h0
      linarith [hRs x₁ x₂])
    (fun y₁ y₂ h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
      simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at h0
      linarith [hRt y₁ y₂])
  obtain ⟨Bpre⟩ := ThetaBordism.slideSecond h2 hN1 s₁ s₂ (ThetaSingularManifold.sepShift hpos s₁ s₂) R
    (fun x₁ x₂ h => by linarith [ThetaSingularManifold.sepShift_lt hpos s₁ s₂ x₁ x₂])
    (fun x₁ x₂ h => by linarith [hRs x₁ x₂])
  obtain ⟨Bpost⟩ := ThetaBordism.slideSecond h2 hN1 t₁ t₂ R (ThetaSingularManifold.sepShift hpos t₁ t₂)
    (fun y₁ y₂ h => by linarith [hRt y₁ y₂])
    (fun y₁ y₂ h => by linarith [ThetaSingularManifold.sepShift_lt hpos t₁ t₂ y₁ y₂])
  exact ⟨(Bpre.trans Bmid).trans Bpost⟩

/-- Left identity: `empty.sum s` is `θ`-bordant to `s`. -/
theorem ThetaBordism.empty_sum {n k N : ℕ} (hpos : 0 < n + k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X) :
    Nonempty (ThetaBordism hN1 ((ThetaSingularManifold.empty n k N hN θ X).sum hpos s) s) := by
  let R := ThetaSingularManifold.sepShift hpos (ThetaSingularManifold.empty n k N hN θ X) s
  let v : EuclideanSpace ℝ (Fin (n + k)) := R • EuclideanSpace.single ⟨0, hpos⟩ 1
  let d : Diffeomorph (𝓡 n) (𝓡 n) (PEmpty ⊕ s.M) s.M ∞ :=
    { toEquiv := Equiv.emptySum PEmpty s.M
      contMDiff_toFun := (ContMDiff.sumElim (f := (PEmpty.elim : PEmpty → s.M))
        (fun x : PEmpty => x.elim) contMDiff_id).congr
        fun z => by cases z with | inl x => exact x.elim | inr _ => rfl
      contMDiff_invFun := ContMDiff.inr }
  have B₁ : ThetaBordism hN1 ((ThetaSingularManifold.empty n k N hN θ X).sum hpos s) (s.shift v) :=
    ThetaBordism.ofDiffeomorph hN1 d
      (fun z => by cases z with | inl x => exact x.elim | inr y => rfl)
      (fun z => by cases z with | inl x => exact x.elim | inr y => rfl)
      (fun z => by cases z with | inl x => exact x.elim | inr y => rfl)
  have B₂ := ThetaBordism.translateTo (hN1 := hN1) (-v) (s.shift v)
  have B₃ : ThetaBordism hN1 ((s.shift v).shift (-v)) s :=
    ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl (𝓡 n) s.M ∞)
      (fun y => by change s.e y = s.e y + v + -v; simp) (fun _ => rfl) (fun _ => rfl)
  exact ⟨(B₁.trans B₂).trans B₃⟩

/-- Right identity: `s.sum empty` is `θ`-bordant to `s`. -/
theorem ThetaBordism.sum_empty {n k N : ℕ} (hpos : 0 < n + k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X) :
    Nonempty (ThetaBordism hN1 (s.sum hpos (ThetaSingularManifold.empty n k N hN θ X)) s) :=
  let d : Diffeomorph (𝓡 n) (𝓡 n) (s.M ⊕ PEmpty) s.M ∞ :=
    { toEquiv := Equiv.sumEmpty s.M PEmpty
      contMDiff_toFun := (ContMDiff.sumElim (g := (PEmpty.elim : PEmpty → s.M))
        contMDiff_id (fun x : PEmpty => x.elim)).congr
        fun z => by cases z with | inl _ => rfl | inr x => exact x.elim
      contMDiff_invFun := ContMDiff.inl }
  ⟨ThetaBordism.ofDiffeomorph hN1 d
    (fun z => by cases z with | inl x => rfl | inr y => exact y.elim)
    (fun z => by cases z with | inl x => rfl | inr y => exact y.elim)
    (fun z => by cases z with | inl x => rfl | inr y => exact y.elim)⟩

/-- Commutativity: `s.sum t` is `θ`-bordant to `t.sum s` when `2 ≤ n + k`. -/
theorem ThetaBordism.sum_comm {n k N : ℕ} (h2 : 2 ≤ n + k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) :
    Nonempty (ThetaBordism hN1 (s.sum (by omega) t) (t.sum (by omega) s)) := by
  let hpos : 0 < n + k := by omega
  let j0 : Fin (n + k) := ⟨0, hpos⟩
  let j1 : Fin (n + k) := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have h10 : j1 ≠ j0 := h01.symm
  let R₁ := ThetaSingularManifold.sepShift hpos s t
  let R₂ := ThetaSingularManifold.sepShift hpos t s
  obtain ⟨_, bs, hbs⟩ := exists_compact_bounds (fun x : s.M => (s.e x) j1)
    ((EuclideanSpace.proj j1).continuous.comp s.e_smooth.continuous)
  obtain ⟨at_, _, hat⟩ := exists_compact_bounds (fun y : t.M => (t.e y) j1)
    ((EuclideanSpace.proj j1).continuous.comp t.e_smooth.continuous)
  let Y : ℝ := bs - at_ + 1
  have hY_sep : ∀ x y, (s.e x) j1 ≠ (t.e y) j1 + Y := fun x y h => by
    dsimp [Y] at h; linarith [(hbs x).2, (hat y).1]
  let t₁ := t.shift (R₁ • EuclideanSpace.single j0 1)
  let t₂ := t₁.shift (Y • EuclideanSpace.single j1 1)
  obtain ⟨B₁⟩ := ThetaBordism.cylUnionAxisTranslate hN1 s t₁ j1 Y j0 h01 (fun x y h => by
    simp only [t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at h
    linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])
  have hdisj_st₂ : ∀ x y, s.e x ≠ t₂.e y := fun x y h => by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j1) h
    simp only [t₂, t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      h10, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, add_zero] at h1
    exact hY_sep x y h1
  have B₂ := ThetaBordism.disjointSumSwap hN1 s t₂ hdisj_st₂
  obtain ⟨B₃⟩ := ThetaBordism.cylUnionAxisTranslate hN1 t₂ s j0 R₂ j1 h10 (fun y x h => by
    simp only [t₂, t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      h10, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, add_zero] at h
    exact hY_sep x y h.symm)
  let s₂ := s.shift (R₂ • EuclideanSpace.single j0 1)
  have hdisj_t₂s₂ : ∀ y x, t₂.e y ≠ s₂.e x := fun y x h => by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j1) h
    simp only [s₂, t₂, t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      h10, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, add_zero] at h1
    exact hY_sep x y h1.symm
  have B₄ := ThetaBordism.disjointSumSwap hN1 t₂ s₂ hdisj_t₂s₂
  obtain ⟨B₅⟩ := ThetaBordism.cylUnionAxisTranslate hN1 s₂ t₂ j0 (-R₁) j1 h10 (fun x y h => by
    simp only [s₂, t₂, t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      h10, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, add_zero] at h
    exact hY_sep x y h)
  let t₃ := t₂.shift ((-R₁) • EuclideanSpace.single j0 1)
  obtain ⟨B₆⟩ := ThetaBordism.cylUnionAxisTranslate hN1 s₂ t₃ j1 (-Y) j0 h01 (fun x y h => by
    simp only [s₂, t₃, t₂, t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      h01, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, add_zero] at h
    linarith [ThetaSingularManifold.sepShift_lt hpos t s y x])
  let t₄ := t₃.shift ((-Y) • EuclideanSpace.single j1 1)
  have hdisj_s₂t₄ : ∀ x y, s₂.e x ≠ t₄.e y := fun x y h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
    simp only [s₂, t₄, t₃, t₂, t₁, ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, h01, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, add_zero] at h0
    linarith [ThetaSingularManifold.sepShift_lt hpos t s y x]
  have B₇ := ThetaBordism.disjointSumSwap hN1 s₂ t₄ hdisj_s₂t₄
  have B₈ : ThetaBordism hN1 (t₄.disjointSum s₂ (fun y x h => hdisj_s₂t₄ x y h.symm)) (t.sum hpos s) :=
    ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl (𝓡 n) (t.M ⊕ s.M) ∞)
      (fun z => by
        cases z with
        | inl y =>
          change t.e y = t.e y + R₁ • EuclideanSpace.single j0 1 + Y • EuclideanSpace.single j1 1 +
            (-R₁) • EuclideanSpace.single j0 1 + (-Y) • EuclideanSpace.single j1 1
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        | inr x => rfl)
      (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl)
  exact ⟨((((((B₁.trans B₂).trans B₃).trans B₄).trans B₅).trans B₆).trans B₇).trans B₈⟩

private def sumAssocDiffeo (n : ℕ) (M₁ M₂ M₃ : Type*)
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂] [IsManifold (𝓡 n) ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₃] [IsManifold (𝓡 n) ∞ M₃] :
    Diffeomorph (𝓡 n) (𝓡 n) ((M₁ ⊕ M₂) ⊕ M₃) (M₁ ⊕ (M₂ ⊕ M₃)) ∞ where
  toEquiv := Equiv.sumAssoc M₁ M₂ M₃
  contMDiff_toFun :=
    (ContMDiff.inl.sumElim (ContMDiff.inr.comp ContMDiff.inl)).sumElim
      (ContMDiff.inr.comp ContMDiff.inr)
  contMDiff_invFun :=
    (ContMDiff.inl.comp ContMDiff.inl).sumElim
      ((ContMDiff.inl.comp ContMDiff.inr).sumElim ContMDiff.inr)

/-- Associativity: `(s.sum t).sum u` is `θ`-bordant to `s.sum (t.sum u)` when `2 ≤ n + k`. -/
theorem ThetaBordism.sum_assoc {n k N : ℕ} (h2 : 2 ≤ n + k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s t u : ThetaSingularManifold n k N hN θ X) :
    Nonempty (ThetaBordism hN1 ((s.sum (by omega) t).sum (by omega) u)
      (s.sum (by omega) (t.sum (by omega) u))) := by
  let hpos : 0 < n + k := by omega
  let j0 : Fin (n + k) := ⟨0, hpos⟩
  let Rst := ThetaSingularManifold.sepShift hpos s t
  let t' := t.shift (Rst • EuclideanSpace.single j0 1)
  obtain ⟨_, bs, hbs⟩ := exists_compact_bounds (fun x : s.M => (s.e x) j0)
    ((EuclideanSpace.proj j0).continuous.comp s.e_smooth.continuous)
  obtain ⟨_, bt, hbt⟩ := exists_compact_bounds (fun y : t'.M => (t'.e y) j0)
    ((EuclideanSpace.proj j0).continuous.comp t'.e_smooth.continuous)
  obtain ⟨au, _, hau⟩ := exists_compact_bounds (fun z : u.M => (u.e z) j0)
    ((EuclideanSpace.proj j0).continuous.comp u.e_smooth.continuous)
  let R : ℝ := max bs bt - au + 1
  have hRsu : ∀ x z, (s.e x) j0 < (u.e z) j0 + R := fun x z => by
    dsimp [R]; linarith [(hbs x).2, (hau z).1, le_max_left bs bt]
  have hRtu : ∀ y z, (t'.e y) j0 < (u.e z) j0 + R := fun y z => by
    dsimp [R]; linarith [(hbt y).2, (hau z).1, le_max_right bs bt]
  let u' := u.shift (R • EuclideanSpace.single j0 1)
  have hdisj_tu : ∀ y z, t'.e y ≠ u'.e z := fun y z h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
    simp only [u', ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at h0
    linarith [hRtu y z]
  let tu' := t'.disjointSum u' hdisj_tu
  have hsep_s_tu : ∀ x w, (s.e x) j0 ≠ (tu'.e w) j0 + 0 := fun x w h => by
    cases w with
    | inl y =>
      change (s.e x) j0 = (t'.e y) j0 + 0 at h
      simp only [t', ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one, add_zero] at h
      linarith [ThetaSingularManifold.sepShift_lt hpos s t x y]
    | inr z =>
      change (s.e x) j0 = (u'.e z) j0 + 0 at h
      simp only [u', ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one, add_zero] at h
      linarith [hRsu x z]
  obtain ⟨B₁⟩ := ThetaBordism.slideSecond h2 hN1 (s.sum hpos t) u
    (ThetaSingularManifold.sepShift hpos (s.sum hpos t) u) R
    (fun w z h => by linarith [ThetaSingularManifold.sepShift_lt hpos (s.sum hpos t) u w z])
    (fun w z h => by
      cases w with
      | inl x => change (s.e x) j0 = (u.e z) j0 + R at h; linarith [hRsu x z]
      | inr y => change (t'.e y) j0 = (u.e z) j0 + R at h; linarith [hRtu y z])
  have B₂ : ThetaBordism hN1 ((s.sum hpos t).disjointSum u' (fun w z h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
      simp only [u', ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at h0
      cases w with
      | inl x => change (s.e x) j0 = (u.e z) j0 + R at h0; linarith [hRsu x z]
      | inr y => change (t'.e y) j0 = (u.e z) j0 + R at h0; linarith [hRtu y z]))
      (s.disjointSum (tu'.shift ((0 : ℝ) • EuclideanSpace.single j0 1)) (fun x w h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
      simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at h0
      exact hsep_s_tu x w h0)) :=
    ThetaBordism.ofDiffeomorph hN1 (sumAssocDiffeo n s.M t.M u.M)
      (fun w => by
        rcases w with (x | y) | z
        · rfl
        · change t'.e y + (0 : ℝ) • EuclideanSpace.single j0 1 = t'.e y; simp
        · change u'.e z + (0 : ℝ) • EuclideanSpace.single j0 1 = u'.e z; simp)
      (fun w => by rcases w with (x | y) | z <;> rfl)
      (fun w => by rcases w with (x | y) | z <;> rfl)
  obtain ⟨B₃⟩ := ThetaBordism.slideSecond h2 hN1 s tu' 0 (ThetaSingularManifold.sepShift hpos s tu')
    hsep_s_tu (fun x w h => by linarith [ThetaSingularManifold.sepShift_lt hpos s tu' x w])
  have B_tu1 := ThetaBordism.translateTo (hN1 := hN1) ((-Rst) • EuclideanSpace.single j0 1) tu'
  have B_tu2 : ThetaBordism hN1 (tu'.shift ((-Rst) • EuclideanSpace.single j0 1))
      (t.disjointSum (u.shift ((R - Rst) • EuclideanSpace.single j0 1)) (fun y z h => by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
        simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          ↓reduceIte, smul_eq_mul, mul_one] at h0
        have ht0 := hRtu y z
        simp only [t', ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          ↓reduceIte, smul_eq_mul, mul_one] at ht0
        linarith)) :=
    ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl (𝓡 n) (t.M ⊕ u.M) ∞)
      (fun w => by
        cases w with
        | inl y =>
          change t.e y = t.e y + Rst • EuclideanSpace.single j0 1 + (-Rst) • EuclideanSpace.single j0 1
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        | inr z =>
          change u.e z + (R - Rst) • EuclideanSpace.single j0 1 =
            u.e z + R • EuclideanSpace.single j0 1 + (-Rst) • EuclideanSpace.single j0 1
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      (fun w => by cases w <;> rfl) (fun w => by cases w <;> rfl)
  obtain ⟨B_tu3⟩ := ThetaBordism.slideSecond h2 hN1 t u (R - Rst) (ThetaSingularManifold.sepShift hpos t u)
    (fun y z h => by
      have ht0 := hRtu y z
      simp only [t', ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at ht0
      linarith)
    (fun y z h => by linarith [ThetaSingularManifold.sepShift_lt hpos t u y z])
  obtain ⟨B₄⟩ := ThetaBordism.sum h2 (ThetaBordism.refl hN1 s) ((B_tu1.trans B_tu2).trans B_tu3)
  exact ⟨((B₁.trans B₂).trans B₃).trans B₄⟩

/-- Right inverse: `s.sum (s.neg hpos hN1)` is `θ`-bordant to `empty` via `uTurnBordismPos`. -/
theorem ThetaBordism.sum_neg_empty {n k N : ℕ} (h2 : 2 ≤ n + k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X) :
    Nonempty (ThetaBordism hN1 (s.sum (by omega) (s.neg (by omega) hN1))
      (ThetaSingularManifold.empty n k N hN θ X)) := by
  let hpos : 0 < n + k := by omega
  let j0 : Fin (n + k) := ⟨0, hpos⟩
  obtain ⟨as, _, has⟩ := exists_compact_bounds (fun x : s.M => (s.e x) j0)
    ((EuclideanSpace.proj j0).continuous.comp s.e_smooth.continuous)
  let R : ℝ := 1 - as
  let s' := s.shift (R • EuclideanSpace.single j0 1)
  have hs'_ge : ∀ x : s'.M, 1 ≤ (s'.e x) j0 := fun x => by
    simp only [s', ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one, R]; linarith [(has x).1]
  obtain ⟨B₁⟩ := ThetaBordism.sum h2
    (ThetaBordism.translateTo (hN1 := hN1) (R • EuclideanSpace.single j0 1) s)
    (ThetaBordism.translateTo (hN1 := hN1) ((uTurnA 1 - R) • EuclideanSpace.single j0 1) (s.neg hpos hN1))
  let t_neg := (s'.neg hpos hN1).shift (uTurnA 1 • EuclideanSpace.single j0 1)
  have B₂ : ThetaBordism hN1 ((s.neg hpos hN1).shift ((uTurnA 1 - R) • EuclideanSpace.single j0 1)) t_neg :=
    ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl (𝓡 n) s.M ∞)
      (fun x => by
        change reflectCoord j0 (s.e x + R • EuclideanSpace.single j0 1) + uTurnA 1 • EuclideanSpace.single j0 1 =
          reflectCoord j0 (s.e x) + (uTurnA 1 - R) • EuclideanSpace.single j0 1
        rw [reflectCoord_add_single]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨B₃⟩ := ThetaBordism.sum h2 (ThetaBordism.refl hN1 s') B₂
  obtain ⟨B₄⟩ := ThetaBordism.slideSecond h2 hN1 s' t_neg (ThetaSingularManifold.sepShift hpos s' t_neg) 0
    (fun x y h => by linarith [ThetaSingularManifold.sepShift_lt hpos s' t_neg x y])
    (fun x y h => by
      change (s'.e x) j0 = (t_neg.e y) j0 + 0 at h
      simp only [t_neg, ThetaSingularManifold.shift, ThetaSingularManifold.neg, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, add_zero] at h
      rw [show (⟨0, hpos⟩ : Fin (n + k)) = j0 from rfl, reflectCoord_apply_eq] at h
      linarith [hs'_ge x, hs'_ge y, uTurnA_one_nonpos])
  have hdisj_s't0 : ∀ x y, s'.e x ≠ (t_neg.shift ((0 : ℝ) • EuclideanSpace.single j0 1)).e y := fun x y h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
    simp only [t_neg, ThetaSingularManifold.shift, ThetaSingularManifold.neg, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, add_zero] at h0
    rw [show (⟨0, hpos⟩ : Fin (n + k)) = j0 from rfl, reflectCoord_apply_eq] at h0
    linarith [hs'_ge x, hs'_ge y, uTurnA_one_nonpos]
  have hdisj_s't : ∀ x y, s'.e x ≠ t_neg.e y := fun x y h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
    simp only [t_neg, ThetaSingularManifold.shift, ThetaSingularManifold.neg, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0
    rw [show (⟨0, hpos⟩ : Fin (n + k)) = j0 from rfl, reflectCoord_apply_eq] at h0
    linarith [hs'_ge x, hs'_ge y, uTurnA_one_nonpos]
  have B₅ : ThetaBordism hN1 (s'.disjointSum (t_neg.shift ((0 : ℝ) • EuclideanSpace.single j0 1)) hdisj_s't0)
      (s'.disjointSum t_neg hdisj_s't) :=
    ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl (𝓡 n) (s.M ⊕ s.M) ∞)
      (fun z => by
        cases z with
        | inl x => rfl
        | inr y => change t_neg.e y = t_neg.e y + (0 : ℝ) • EuclideanSpace.single j0 1; simp)
      (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl)
  have B₆ := uTurnBordismPos hpos hN1 s' hs'_ge
  exact ⟨(((B₁.trans B₃).trans B₄).trans B₅).trans B₆⟩

end SumAndLaws

end SymmetryPhysics.Topology.GeometricBordism.Theta
