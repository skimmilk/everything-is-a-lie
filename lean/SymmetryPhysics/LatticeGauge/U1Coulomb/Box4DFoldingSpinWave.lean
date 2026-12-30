/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DVillainModel
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.U1D4SpinWave

/-!
# Half-Integer Reflection Folding & Free-Boundary Spin-Wave Perimeter Bound on `Λ_N`

Transfers the exact 4D periodic-torus spin-wave perimeter bound from `U1D4SpinWave.lean` on
`T⁴(2N)` to the free-boundary 4D cubical box `Λ_N = [0, N - 1]^4` (`N ≥ 2`, where
`H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`):

1. Half-integer reflection group `G = (Fin 4 → Bool)` acting on `Cell (isoL (2 * N)) k` via
   `reflectCell N g c` and `reflectCochain N g ω`, commuting with `sdAdj` (`sdAdj_reflectCochain`)
   and preserving the `L²` inner product (`cochainDot_reflectCochain`).
2. `G`-symmetrization `fold2 N B₀ = ∑_g reflectCochain N g B₀` vanishes identically on every
   plaquette crossing the boundary cuts `x_μ = N - 1` or `x_μ = 2N - 1` (`fold2_eq_zero_at_cut`).
3. Restricting `fold2 N B₀` to `Λ_N` obeys `d₁* (restrict (fold2 N B₀)) = J_{R×T}` (for the
   corner/boundary `R × T` loop at `x₁ = x₂ = 0`) and `‖restrict (fold2 N B₀)‖₂² ≤ 108 (2R + 2T)`
   (`exists_boxRect_spinWave_bound`), yielding `boxSpinWaveEnergy_rect_le` for `N ≥ 2, 1 ≤ R, T < N`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

noncomputable section

section ReflectionGroup

/-- Orientation sign `(-1)^{#{μ ∈ I | g μ = true}}` under coordinate reflection mask `g`. -/
def reflectSign (g : Fin 4 → Bool) (I : Finset (Fin 4)) : ℝ :=
  (-1 : ℝ) ^ (I.filter (fun μ => g μ)).card

lemma reflectSign_sq (g : Fin 4 → Bool) (I : Finset (Fin 4)) :
    reflectSign g I * reflectSign g I = 1 := by
  unfold reflectSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma reflectSign_insert {g : Fin 4 → Bool} {I : Finset (Fin 4)} {μ : Fin 4} (hμ : μ ∉ I) :
    reflectSign g (insert μ I) = (if g μ then -1 else 1) * reflectSign g I := by
  unfold reflectSign
  by_cases hg : g μ = true
  · have hFilt : (insert μ I).filter (fun ρ => g ρ) = insert μ (I.filter (fun ρ => g ρ)) := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl fun h => Or.inr ⟨h, h2⟩,
        fun h => h.elim (fun h1 => ⟨Or.inl h1, h1 ▸ hg⟩) fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    have hNot : μ ∉ I.filter (fun ρ => g ρ) := fun h => hμ (Finset.mem_filter.mp h).1
    rw [if_pos hg, hFilt, Finset.card_insert_of_notMem hNot, pow_succ]; ring
  · have hFilt : (insert μ I).filter (fun ρ => g ρ) = I.filter (fun ρ => g ρ) := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left fun h => hg (h ▸ h2), h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    rw [if_neg hg, hFilt, one_mul]

lemma reflectSign_mul (g h : Fin 4 → Bool) (I : Finset (Fin 4)) :
    reflectSign g I * reflectSign h I = reflectSign (fun μ => xor (g μ) (h μ)) I := by
  induction I using Finset.induction_on with
  | empty => simp [reflectSign]
  | @insert μ s hμ ih =>
    rw [reflectSign_insert hμ, reflectSign_insert hμ, reflectSign_insert hμ]
    have hBit : (if g μ then (-1 : ℝ) else 1) * (if h μ then -1 else 1) =
        if xor (g μ) (h μ) then -1 else 1 := by cases g μ <;> cases h μ <;> norm_num
    linear_combination (reflectSign g s * reflectSign h s) * hBit + (if xor (g μ) (h μ) then (-1 : ℝ) else 1) * ih

/-- Half-integer reflection `x_μ ↦ -x_μ - 1` (or `-x_μ - 2` when `μ ∈ c.dir`) on `Cell (isoL (2*N)) k`. -/
def reflectCell (N : ℕ) (g : Fin 4 → Bool) {k : ℕ} (c : Cell (isoL (2 * N)) k) :
    Cell (isoL (2 * N)) k :=
  (c.1, fun μ => if g μ then (if μ ∈ c.1.1 then -c.2 μ - 2 else -c.2 μ - 1) else c.2 μ)

lemma reflectCell_invol (N : ℕ) (g : Fin 4 → Bool) {k : ℕ} (c : Cell (isoL (2 * N)) k) :
    reflectCell N g (reflectCell N g c) = c := by
  rcases c with ⟨I, x⟩; refine Prod.ext rfl (funext fun μ => ?_)
  dsimp only [reflectCell]; by_cases hg : g μ = true
  · rw [if_pos hg, if_pos hg]; by_cases hμ : μ ∈ I.1 <;> simp [hμ]
  · simp [hg]

lemma reflectCell_comp (N : ℕ) (g h : Fin 4 → Bool) {k : ℕ} (c : Cell (isoL (2 * N)) k) :
    reflectCell N g (reflectCell N h c) = reflectCell N (fun μ => xor (g μ) (h μ)) c := by
  rcases c with ⟨I, x⟩; refine Prod.ext rfl (funext fun μ => ?_)
  dsimp only [reflectCell]
  rcases Bool.eq_false_or_eq_true (g μ) with hg | hg <;>
    rcases Bool.eq_false_or_eq_true (h μ) with hh | hh <;>
    simp [hg, hh]
  by_cases hμ : μ ∈ I.1 <;> simp [hμ]

def reflectCellEquiv (N : ℕ) (g : Fin 4 → Bool) (k : ℕ) :
    Cell (isoL (2 * N)) k ≃ Cell (isoL (2 * N)) k where
  toFun := reflectCell N g
  invFun := reflectCell N g
  left_inv := reflectCell_invol N g
  right_inv := reflectCell_invol N g

/-- Pullback of a real `k`-cochain on `T⁴(2N)` by half-integer reflection `g`. -/
def reflectCochain (N : ℕ) (g : Fin 4 → Bool) {k : ℕ} (ω : SCochain ℝ (isoL (2 * N)) k) :
    SCochain ℝ (isoL (2 * N)) k :=
  fun c => reflectSign g c.1.1 * ω (reflectCell N g c)

lemma reflectCochain_comp (N : ℕ) (g h : Fin 4 → Bool) {k : ℕ} (ω : SCochain ℝ (isoL (2 * N)) k) :
    reflectCochain N g (reflectCochain N h ω) = reflectCochain N (fun μ => xor (g μ) (h μ)) ω := by
  ext c; unfold reflectCochain
  have hDir : (reflectCell N g c).1 = c.1 := rfl
  rw [hDir, reflectCell_comp, ← mul_assoc, reflectSign_mul]
  simp_rw [Bool.xor_comm (h _) (g _)]

/-- Exact equivariance of `sdAdj` under half-integer reflections `g : Fin 4 → Bool`. -/
theorem sdAdj_reflectCochain (N : ℕ) (g : Fin 4 → Bool) {k : ℕ}
    (η : SCochain ℝ (isoL (2 * N)) (k + 1)) :
    sdAdj ℝ (isoL (2 * N)) k (reflectCochain N g η) = reflectCochain N g (sdAdj ℝ (isoL (2 * N)) k η) := by
  ext ⟨I, x⟩
  simp only [sdAdj, LinearMap.coe_mk, AddHom.coe_mk, reflectCochain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  change (if h : μ ∉ I.1 then (orientSign μ (insert μ I.1) : ℝ) *
      (reflectSign g (insert μ I.1) * η (reflectCell N g (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x - stepVec (isoL (2 * N)) μ)) -
       reflectSign g (insert μ I.1) * η (reflectCell N g (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x))) else 0) =
    reflectSign g I.1 * (if h : μ ∉ I.1 then (orientSign μ (insert μ I.1) : ℝ) *
      (η (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, (reflectCell N g (I, x)).2 - stepVec (isoL (2 * N)) μ) -
       η (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, (reflectCell N g (I, x)).2)) else 0)
  by_cases hμ : μ ∉ I.1
  · rw [dif_pos hμ, dif_pos hμ]
    let J : Dir (k + 1) := ⟨insert μ I.1, card_insert_of_not_mem I.2 hμ⟩
    have hSign : reflectSign g J.1 = (if g μ then -1 else 1) * reflectSign g I.1 := reflectSign_insert hμ
    by_cases hg : g μ = true
    · rw [if_pos hg] at hSign
      have hBack : reflectCell N g (J, x - stepVec (isoL (2 * N)) μ) =
          (J, (reflectCell N g (I, x)).2) := by
        refine Prod.ext rfl (funext fun ρ => ?_); dsimp only [reflectCell, J]
        by_cases hρ : ρ = μ
        · subst hρ; simp [hg, stepVec, hμ]; ring
        · have hIns : (ρ ∈ insert μ I.1) ↔ (ρ ∈ I.1) := by simp [Finset.mem_insert, hρ]
          simp [stepVec, hρ, hIns]
      have hFwd : reflectCell N g (J, x) = (J, (reflectCell N g (I, x)).2 - stepVec (isoL (2 * N)) μ) := by
        refine Prod.ext rfl (funext fun ρ => ?_); dsimp only [reflectCell, J]
        by_cases hρ : ρ = μ
        · subst hρ; simp [hg, stepVec, hμ]; ring
        · have hIns : (ρ ∈ insert μ I.1) ↔ (ρ ∈ I.1) := by simp [Finset.mem_insert, hρ]
          simp [stepVec, hρ, hIns]
      change (orientSign μ J.1 : ℝ) * (reflectSign g J.1 * η (reflectCell N g (J, x - stepVec (isoL (2 * N)) μ)) -
          reflectSign g J.1 * η (reflectCell N g (J, x))) =
        reflectSign g I.1 * ((orientSign μ J.1 : ℝ) *
          (η (J, (reflectCell N g (I, x)).2 - stepVec (isoL (2 * N)) μ) - η (J, (reflectCell N g (I, x)).2)))
      rw [hBack, hFwd, hSign]; ring
    · rw [if_neg hg, one_mul] at hSign
      have hBack : reflectCell N g (J, x - stepVec (isoL (2 * N)) μ) =
          (J, (reflectCell N g (I, x)).2 - stepVec (isoL (2 * N)) μ) := by
        refine Prod.ext rfl (funext fun ρ => ?_); dsimp only [reflectCell, J]
        by_cases hρ : ρ = μ
        · subst hρ; simp [hg, stepVec]
        · have hIns : (ρ ∈ insert μ I.1) ↔ (ρ ∈ I.1) := by simp [Finset.mem_insert, hρ]
          simp [stepVec, hρ, hIns]
      have hFwd : reflectCell N g (J, x) = (J, (reflectCell N g (I, x)).2) := by
        refine Prod.ext rfl (funext fun ρ => ?_); dsimp only [reflectCell, J]
        by_cases hρ : ρ = μ
        · subst hρ; simp [hg]
        · have hIns : (ρ ∈ insert μ I.1) ↔ (ρ ∈ I.1) := by simp [Finset.mem_insert, hρ]
          simp [hIns]
      change (orientSign μ J.1 : ℝ) * (reflectSign g J.1 * η (reflectCell N g (J, x - stepVec (isoL (2 * N)) μ)) -
          reflectSign g J.1 * η (reflectCell N g (J, x))) =
        reflectSign g I.1 * ((orientSign μ J.1 : ℝ) *
          (η (J, (reflectCell N g (I, x)).2 - stepVec (isoL (2 * N)) μ) - η (J, (reflectCell N g (I, x)).2)))
      rw [hBack, hFwd, hSign]; ring
  · rw [dif_neg hμ, dif_neg hμ, mul_zero]

/-- `L²` isometry of half-integer reflections on `T⁴(2N)`. -/
lemma cochainDot_reflectCochain (N : ℕ) [NeZero (2 * N)] (g : Fin 4 → Bool) {k : ℕ}
    (α : SCochain ℝ (isoL (2 * N)) k) :
    cochainDot ℝ (reflectCochain N g α) (reflectCochain N g α) = cochainDot ℝ α α := by
  unfold cochainDot reflectCochain
  have hPt : ∀ c : Cell (isoL (2 * N)) k,
      (reflectSign g c.1.1 * α (reflectCell N g c)) * (reflectSign g c.1.1 * α (reflectCell N g c)) =
      α (reflectCell N g c) * α (reflectCell N g c) := fun c => by
    have hs := reflectSign_sq g c.1.1; linear_combination (α (reflectCell N g c) * α (reflectCell N g c)) * hs
  simp_rw [hPt]
  exact Fintype.sum_equiv (reflectCellEquiv N g k) _ _ fun _ => rfl

/-- `G`-symmetrization of a 2-cochain on `T⁴(2N)`. -/
def fold2 (N : ℕ) (B₀ : SCochain ℝ (isoL (2 * N)) 2) : SCochain ℝ (isoL (2 * N)) 2 :=
  fun p => ∑ g : Fin 4 → Bool, reflectCochain N g B₀ p

lemma reflectCochain_fold2 (N : ℕ) (h : Fin 4 → Bool) (B₀ : SCochain ℝ (isoL (2 * N)) 2) :
    reflectCochain N h (fold2 N B₀) = fold2 N B₀ := by
  ext p
  change reflectSign h p.1.1 * ∑ g : Fin 4 → Bool, reflectCochain N g B₀ (reflectCell N h p) =
    ∑ g : Fin 4 → Bool, reflectCochain N g B₀ p
  rw [Finset.mul_sum]
  have hRe : ∀ g : Fin 4 → Bool, reflectSign h p.1.1 * reflectCochain N g B₀ (reflectCell N h p) =
      reflectCochain N (fun μ => xor (h μ) (g μ)) B₀ p := fun g =>
    congrFun (reflectCochain_comp N h g B₀) p
  simp_rw [hRe]
  exact Fintype.sum_equiv
    { toFun := fun g μ => xor (h μ) (g μ)
      invFun := fun g μ => xor (h μ) (g μ)
      left_inv := fun g => funext fun μ => by dsimp only; cases h μ <;> cases g μ <;> rfl
      right_inv := fun g => funext fun μ => by dsimp only; cases h μ <;> cases g μ <;> rfl } _ _ fun _ => rfl

/-- **Exact Boundary-Cut Vanishing:** `fold2 N B₀` vanishes on every plaquette crossing `x_μ = N - 1`
or `x_μ = 2N - 1`, because the single-axis reflection `g_μ` fixes the plaquette with sign `-1`. -/
theorem fold2_eq_zero_at_cut (N : ℕ) (B₀ : SCochain ℝ (isoL (2 * N)) 2) (p : Cell (isoL (2 * N)) 2)
    {μ : Fin 4} (hμ : μ ∈ p.1.1)
    (hCut : p.2 μ = ((N - 1 : ℕ) : ZMod (2 * N)) ∨ p.2 μ = (-1 : ZMod (2 * N))) (hN : 1 ≤ N) :
    fold2 N B₀ p = 0 := by
  let g : Fin 4 → Bool := fun ρ => decide (ρ = μ)
  have hInv := congrFun (reflectCochain_fold2 N g B₀) p
  have hSign : reflectSign g p.1.1 = -1 := by
    unfold reflectSign
    have hFilt : p.1.1.filter (fun ρ => g ρ) = {μ} := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_singleton, g, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hμ, h⟩⟩
    rw [hFilt, Finset.card_singleton, pow_one]
  have hFix : reflectCell N g p = p := by
    rcases p with ⟨I, x⟩; refine Prod.ext rfl (funext fun ρ => ?_)
    dsimp only [reflectCell, g]; by_cases hρ : ρ = μ
    · subst hρ; simp only [decide_true, ↓reduceIte, hμ]
      rcases hCut with h1 | h2
      · dsimp only at h1; rw [h1]
        have h2N : ((2 * N : ℕ) : ZMod (2 * N)) = 0 := ZMod.natCast_self (2 * N)
        have hEq : (((N - 1 : ℕ) : ZMod (2 * N)) + ((N - 1 : ℕ) : ZMod (2 * N)) + 2) = 0 := by
          have hNat : (N - 1) + (N - 1) + 2 = 2 * N := by omega
          have hCast : (((N - 1 + (N - 1) + 2 : ℕ) : ZMod (2 * N))) = 0 := by rw [hNat, h2N]
          push_cast at hCast; exact hCast
        linear_combination -hEq
      · dsimp only at h2; rw [h2]; ring
    · simp [hρ]
  unfold reflectCochain at hInv
  rw [hSign, hFix] at hInv; linarith

end ReflectionGroup

/-! ### 2. Embedding `Λ_N ↪ T⁴(2N)` & Volume-Uniform Free-Boundary Spin-Wave Perimeter Bound -/

section FoldingSpinWave

/-- Canonical embedding of `BoxCell (isoL N) k` into `Cell (isoL (2 * N)) k` (the `0`-orthant). -/
def embBoxCell (N : ℕ) {k : ℕ} (c : BoxCell (isoL N) k) : Cell (isoL (2 * N)) k :=
  (c.1.1, fun μ => ((c.1.2 μ).val : ZMod (2 * N)))

/-- Restriction of a 2-cochain on `T⁴(2N)` to the free-boundary box `Λ_N`. -/
def restrictBox2 (N : ℕ) (B : SCochain ℝ (isoL (2 * N)) 2) : BCochain ℝ (isoL N) 2 :=
  fun p => B (embBoxCell N p)

/-- Because `fold2 N B₀` vanishes on every boundary-crossing plaquette, its free-boundary
codifferential on `Λ_N` equals the torus codifferential restricted to `Λ_N`. -/
theorem bdAdj_restrict_fold2 (N : ℕ) (hN : 2 ≤ N) (B₀ : SCochain ℝ (isoL (2 * N)) 2)
    (e : BoxCell (isoL N) 1) :
    bdAdj ℝ (isoL N) 1 (restrictBox2 N (fold2 N B₀)) e =
      sdAdj ℝ (isoL (2 * N)) 1 (fold2 N B₀) (embBoxCell N e) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  simp only [bdAdj, sdAdj, LinearMap.coe_mk, AddHom.coe_mk, restrictBox2, embBoxCell]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∉ e.1.1.1
  · rw [dif_pos hμ, dif_pos hμ]; congr 1; congr 1
    · by_cases hpos : 0 < (e.1.2 μ).val
      · rw [dif_pos hpos]; congr 1; refine Prod.ext rfl (funext fun ρ => ?_)
        dsimp only [boxCofaceBack]; by_cases hρ : ρ = μ
        · subst hρ; simp only [boxStepBack_self, Pi.sub_apply, stepVec, Pi.single_eq_same]
          rw [Nat.cast_sub hpos, Nat.cast_one]
        · simp [stepVec, hρ]
      · rw [dif_neg hpos]; symm
        refine fold2_eq_zero_at_cut N B₀ _ (Finset.mem_insert_self μ e.1.1.1) (Or.inr ?_) (by omega)
        simp [show (e.1.2 μ).val = 0 by omega, stepVec]
    · by_cases hlt : (e.1.2 μ).val + 1 < N
      · rw [dif_pos hlt]; rfl
      · rw [dif_neg hlt]; symm
        refine fold2_eq_zero_at_cut N B₀ _ (Finset.mem_insert_self μ e.1.1.1) (Or.inl ?_) (by omega)
        have hEq : (e.1.2 μ).val = N - 1 := by have := (e.1.2 μ).isLt; dsimp only [isoL] at this; omega
        simp [hEq]
  · rw [dif_neg hμ, dif_neg hμ]

/-- Exact `L²` norm bound `‖restrictBox2 N (fold2 N B₀)‖₂² ≤ 16 ‖B₀‖₂²` via the 16 disjoint orthants. -/
theorem bDot_restrict_fold2_le (N : ℕ) (hN : 2 ≤ N) (B₀ : SCochain ℝ (isoL (2 * N)) 2) :
    have : NeZero (2 * N) := ⟨by omega⟩
    bDot ℝ (restrictBox2 N (fold2 N B₀)) (restrictBox2 N (fold2 N B₀)) ≤
      16 * cochainDot ℝ B₀ B₀ := by
  have : NeZero (2 * N) := ⟨by omega⟩
  let f : (Fin 4 → Bool) × BoxCell (isoL N) 2 → Cell (isoL (2 * N)) 2 :=
    fun gp => reflectCell N gp.1 (embBoxCell N gp.2)
  have hfInj : Function.Injective f := by
    intro ⟨g₁, p₁⟩ ⟨g₂, p₂⟩ hEq
    have hDir : p₁.1.1 = p₂.1.1 := by simpa [f, reflectCell, embBoxCell] using congrArg Prod.fst hEq
    have hCoord : ∀ μ : Fin 4, g₁ μ = g₂ μ ∧ (p₁.1.2 μ).val = (p₂.1.2 μ).val := fun μ => by
      have hv := congrFun (congrArg Prod.snd hEq) μ
      dsimp only [f, reflectCell, embBoxCell] at hv
      have hLt1 : (p₁.1.2 μ).val < N := (p₁.1.2 μ).isLt
      have hLt2 : (p₂.1.2 μ).val < N := (p₂.1.2 μ).isLt
      have hValLt : ∀ (p : BoxCell (isoL N) 2) (b : Bool),
          (if b then (if μ ∈ p.1.1.1 then -((p.1.2 μ).val : ZMod (2 * N)) - 2 else -((p.1.2 μ).val : ZMod (2 * N)) - 1)
            else ((p.1.2 μ).val : ZMod (2 * N))).val < N ↔ b = false := fun p b => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
          have hP : (p.1.2 μ).val < N := (p.1.2 μ).isLt
          rw [ZMod.val_natCast_of_lt (by omega)]; exact hP
        · simp only [↓reduceIte, Bool.true_eq_false, iff_false, not_lt]
          by_cases hμ : μ ∈ p.1.1.1
          · rw [if_pos hμ]
            have hValid : (p.1.2 μ).val + 1 < N := p.2 μ hμ
            have hEqZ : -((p.1.2 μ).val : ZMod (2 * N)) - 2 = (((2 * N - 2 - (p.1.2 μ).val : ℕ) : ZMod (2 * N))) := by
              have hNat : (2 * N - 2 - (p.1.2 μ).val) + (p.1.2 μ).val + 2 = 2 * N := by omega
              have hC : (((2 * N - 2 - (p.1.2 μ).val + (p.1.2 μ).val + 2 : ℕ) : ZMod (2 * N))) = 0 := by rw [hNat, ZMod.natCast_self]
              push_cast at hC; linear_combination -hC
            rw [hEqZ, ZMod.val_natCast_of_lt (by omega)]; omega
          · rw [if_neg hμ]
            have hLt : (p.1.2 μ).val < N := (p.1.2 μ).isLt
            have hEqZ : -((p.1.2 μ).val : ZMod (2 * N)) - 1 = (((2 * N - 1 - (p.1.2 μ).val : ℕ) : ZMod (2 * N))) := by
              have hNat : (2 * N - 1 - (p.1.2 μ).val) + (p.1.2 μ).val + 1 = 2 * N := by omega
              have hC : (((2 * N - 1 - (p.1.2 μ).val + (p.1.2 μ).val + 1 : ℕ) : ZMod (2 * N))) = 0 := by rw [hNat, ZMod.natCast_self]
              push_cast at hC; linear_combination -hC
            rw [hEqZ, ZMod.val_natCast_of_lt (by omega)]; omega
      have hB : g₁ μ = g₂ μ := by
        have h1 := hValLt p₁ (g₁ μ); have h2 := hValLt p₂ (g₂ μ)
        rw [hv] at h1
        have hIff : g₁ μ = false ↔ g₂ μ = false := h1.symm.trans h2
        cases hg1 : g₁ μ <;> cases hg2 : g₂ μ <;> simp_all
      refine ⟨hB, ?_⟩
      simp only [hB] at hv; cases hg2 : g₂ μ <;> simp only [hg2, Bool.false_eq_true, ↓reduceIte] at hv
      · have hV := congrArg ZMod.val hv
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV
      · have hDirM : (μ ∈ p₁.1.1.1) ↔ (μ ∈ p₂.1.1.1) := by rw [hDir]
        by_cases hμ : μ ∈ p₂.1.1.1
        · rw [if_pos (hDirM.mpr hμ), if_pos hμ] at hv
          have hv' : ((p₁.1.2 μ).val : ZMod (2 * N)) = ((p₂.1.2 μ).val : ZMod (2 * N)) := by linear_combination -hv
          have hV := congrArg ZMod.val hv'
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV
        · rw [if_neg (mt hDirM.mp hμ), if_neg hμ] at hv
          have hv' : ((p₁.1.2 μ).val : ZMod (2 * N)) = ((p₂.1.2 μ).val : ZMod (2 * N)) := by linear_combination -hv
          have hV := congrArg ZMod.val hv'
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV
    exact Prod.ext (funext fun μ => (hCoord μ).1) (boxCell_ext (congrArg Subtype.val hDir) fun μ => (hCoord μ).2)
  have h16 : 16 * bDot ℝ (restrictBox2 N (fold2 N B₀)) (restrictBox2 N (fold2 N B₀)) ≤
      cochainDot ℝ (fold2 N B₀) (fold2 N B₀) := by
    have hSumImg : ∑ gp : (Fin 4 → Bool) × BoxCell (isoL N) 2, (fold2 N B₀ (f gp)) ^ 2 ≤
        cochainDot ℝ (fold2 N B₀) (fold2 N B₀) := by
      unfold cochainDot
      rw [show (∑ c : Cell (isoL (2 * N)) 2, fold2 N B₀ c * fold2 N B₀ c) =
          ∑ c : Cell (isoL (2 * N)) 2, (fold2 N B₀ c) ^ 2 from Finset.sum_congr rfl fun _ _ => (sq _).symm,
        ← Finset.sum_image (s := Finset.univ) (f := fun c => (fold2 N B₀ c) ^ 2) (g := f) (fun _ _ _ _ h => hfInj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hConst : ∀ gp : (Fin 4 → Bool) × BoxCell (isoL N) 2,
        (fold2 N B₀ (f gp)) ^ 2 = (restrictBox2 N (fold2 N B₀) gp.2) ^ 2 := fun ⟨g, p⟩ => by
      have hInv := congrFun (reflectCochain_fold2 N g B₀) (embBoxCell N p)
      unfold reflectCochain at hInv
      have hs := reflectSign_sq g (embBoxCell N p).1.1
      change (fold2 N B₀ (reflectCell N g (embBoxCell N p))) ^ 2 = (fold2 N B₀ (embBoxCell N p)) ^ 2
      rw [← hInv]; linear_combination -(fold2 N B₀ (reflectCell N g (embBoxCell N p))) ^ 2 * hs
    rw [Fintype.sum_prod_type] at hSumImg
    simp_rw [hConst] at hSumImg
    have hCardG : Fintype.card (Fin 4 → Bool) = 16 := by decide
    simp only [Finset.sum_const, Finset.card_univ, hCardG, nsmul_eq_mul, Nat.cast_ofNat] at hSumImg
    rwa [← bDot_self_eq_sum_sq] at hSumImg
  have hCS : cochainDot ℝ (fold2 N B₀) (fold2 N B₀) ≤ 256 * cochainDot ℝ B₀ B₀ := by
    have hPt : ∀ p : Cell (isoL (2 * N)) 2, (fold2 N B₀ p) ^ 2 ≤
        16 * ∑ g : Fin 4 → Bool, (reflectCochain N g B₀ p) ^ 2 := fun p => by
      have hSq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 → Bool))
        (fun _ => (1 : ℝ)) (fun g => reflectCochain N g B₀ p)
      have hCardG : ∑ _g : Fin 4 → Bool, (1 : ℝ) ^ 2 = 16 := by norm_num
      simpa [fold2, hCardG] using hSq
    unfold cochainDot
    calc ∑ p : Cell (isoL (2 * N)) 2, fold2 N B₀ p * fold2 N B₀ p
        = ∑ p : Cell (isoL (2 * N)) 2, (fold2 N B₀ p) ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
      _ ≤ ∑ p : Cell (isoL (2 * N)) 2, 16 * ∑ g : Fin 4 → Bool, (reflectCochain N g B₀ p) ^ 2 :=
          Finset.sum_le_sum fun p _ => hPt p
      _ = 16 * ∑ g : Fin 4 → Bool, cochainDot ℝ (reflectCochain N g B₀) (reflectCochain N g B₀) := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun p _ => sq _
      _ = 16 * ∑ _g : Fin 4 → Bool, cochainDot ℝ B₀ B₀ := by
          congr 1; exact Finset.sum_congr rfl fun g _ => cochainDot_reflectCochain N g B₀
      _ = 256 * cochainDot ℝ B₀ B₀ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [show (Fintype.card (Fin 4 → Bool) : ℝ) = 16 by norm_cast]; ring
  linarith

lemma zmod_neg_sub_val {N a k : ℕ} (h : a + k ≤ 2 * N) (hPos : 0 < a + k) :
    (-(a : ZMod (2 * N)) - (k : ZMod (2 * N))).val = 2 * N - k - a := by
  have hNat : (2 * N - k - a) + a + k = 2 * N := by omega
  have hC : (((2 * N - k - a + a + k : ℕ) : ZMod (2 * N))) = 0 := by rw [hNat, ZMod.natCast_self]
  push_cast at hC
  rw [show -(a : ZMod (2 * N)) - (k : ZMod (2 * N)) = ((2 * N - k - a : ℕ) : ZMod (2 * N)) by linear_combination -hC,
    ZMod.val_natCast_of_lt (by omega)]

lemma zmod_sub_one_val {M : ℕ} [NeZero M] {z : ZMod M} (hz : z ≠ 0) :
    (z - 1).val = z.val - 1 := by
  have hPos : 0 < z.val := Nat.pos_of_ne_zero fun h0 => hz ((ZMod.val_eq_zero _).mp h0)
  rw [show z - 1 = (((z.val - 1 : ℕ) : ZMod M)) by rw [Nat.cast_sub hPos, ZMod.natCast_zmod_val, Nat.cast_one],
    ZMod.val_natCast_of_lt (by have := z.val_lt; omega)]

/-- **Volume-Uniform Free-Boundary Spin-Wave Perimeter Bound on `Λ_N`:**
For every `N ≥ 2` and every rectangular `R × T` Wilson loop (`1 ≤ R, T < N`), there exists a
real 2-cochain `B` on `Λ_N` with `d₁* B = J_{R×T}` and `‖B‖₂² ≤ 108 (2R + 2T)`. -/
theorem exists_boxRect_spinWave_bound (N R T : ℕ) (hN : 2 ≤ N)
    (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N) :
    ∃ B : BCochain ℝ (isoL N) 2,
      bdAdj ℝ (isoL N) 1 B = (fun e => (boxRectLoopCurrent N R T e : ℝ)) ∧
      bDot ℝ B B ≤ 108 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  let Jzm := rectLoopCurrentZM (2 * N) R T hR (by omega) hT (by omega)
  obtain ⟨Φ, hΦ⟩ := exists_spinWave_solve (isoL (2 * N)) Jzm
  let B₀ : SCochain ℝ (isoL (2 * N)) 2 := sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp
  -- Show `sdAdj 0 Jzm = 0` by realizing `Jzm = sdAdj 1 S₀` on `T⁴(2N)`.
  let S₀ : SCochain ℝ (isoL (2 * N)) 2 := fun p =>
    if p.1 = dir03 ∧ (p.2 0).val < R ∧ p.2 1 = 0 ∧ p.2 2 = 0 ∧ (p.2 3).val < T then 1 else 0
  have hJeqS : rectLoopCurrent (2 * N) R T = sdAdj ℝ (isoL (2 * N)) 1 S₀ := by
    ext ⟨I, x⟩; obtain ⟨μ, rfl⟩ := dir1Equiv.surjective I
    have hRne : (R : ZMod (2 * N)) ≠ 0 := fun h => by
      have := (ZMod.val_eq_zero _).mpr h; rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
    have hTne : (T : ZMod (2 * N)) ≠ 0 := fun h => by
      have := (ZMod.val_eq_zero _).mpr h; rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
    have hKillT : ∀ ν : Fin 4, insert ν (dir1 μ).1 ≠ ({0, 3} : Finset (Fin 4)) →
        (if h : ν ∉ (dir1 μ).1 then (orientSign ν (insert ν (dir1 μ).1) : ℝ) *
          (S₀ (⟨insert ν (dir1 μ).1, card_insert_of_not_mem (dir1 μ).2 h⟩, x - stepVec (isoL (2 * N)) ν) -
           S₀ (⟨insert ν (dir1 μ).1, card_insert_of_not_mem (dir1 μ).2 h⟩, x)) else 0) = 0 := fun ν hne => by
      by_cases hν : ν ∉ (dir1 μ).1
      · rw [dif_pos hν]
        have hNot : (⟨insert ν (dir1 μ).1, card_insert_of_not_mem (dir1 μ).2 hν⟩ : Dir 2) ≠ dir03 :=
          fun h => hne (congrArg Subtype.val h)
        simp [S₀, hNot]
      · rw [dif_neg hν]
    simp only [rectLoopCurrent, sdAdj, LinearMap.coe_mk, AddHom.coe_mk, dir1Equiv, Equiv.coe_fn_mk]
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
    · rw [if_pos rfl, Finset.sum_eq_single (3 : Fin 4)]
      · have h3not : (3 : Fin 4) ∉ (dir1 0).1 := by decide
        rw [dif_pos h3not, show orientSign 3 (insert 3 (dir1 0).1) = -1 by unfold orientSign dir1; decide]
        have hIns : (⟨insert 3 (dir1 0).1, card_insert_of_not_mem (dir1 0).2 h3not⟩ : Dir 2) = dir03 := by
          apply Subtype.ext; dsimp only; decide
        have hSub3 : (x - stepVec (isoL (2 * N)) 3) 3 = x 3 - 1 := by simp [stepVec]
        have hSubO : ∀ ρ : Fin 4, ρ ≠ 3 → (x - stepVec (isoL (2 * N)) 3) ρ = x ρ := fun ρ hρ => by simp [stepVec, hρ]
        have hEq1 : S₀ (⟨insert 3 (dir1 0).1, card_insert_of_not_mem (dir1 0).2 h3not⟩, x - stepVec (isoL (2 * N)) 3) =
            if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3 - 1).val < T then 1 else 0 := by
          dsimp only [S₀]; rw [hIns]; simp [hSub3, hSubO 0 (by decide), hSubO 1 (by decide), hSubO 2 (by decide)]
        have hEq2 : S₀ (⟨insert 3 (dir1 0).1, card_insert_of_not_mem (dir1 0).2 h3not⟩, x) =
            if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then 1 else 0 := by
          dsimp only [S₀]; rw [hIns]; simp
        rw [hEq1, hEq2]; push_cast
        by_cases hc : (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0
        · by_cases hz : x 3 = 0
          · have hM1 : (x 3 - 1).val = 2 * N - 1 := by
              have h := zmod_neg_sub_val (N := N) (a := 0) (k := 1) (by omega) (by omega)
              simpa [hz] using h
            rw [hM1, show (x 3).val = 0 by rw [hz]; exact ZMod.val_zero]
            simp [hc, hz, show ¬ (2 * N - 1) < T by omega, show (0 : ℕ) < T by omega]
          · have hTiff : x 3 = (T : ZMod (2 * N)) ↔ (x 3).val = T :=
              ⟨fun h => by rw [h]; change ((T : ZMod (2 * N))).val = T; exact ZMod.val_natCast_of_lt (by omega),
               fun h => by rw [← h, ZMod.natCast_zmod_val]⟩
            rw [zmod_sub_one_val hz]
            rcases lt_trichotomy (x 3).val T with hlt | heq | hgt
            · simp [hc, hz, hlt, show (x 3).val - 1 < T by omega, show x 3 ≠ (T : ZMod (2 * N)) from mt hTiff.mp hlt.ne]
            · rw [heq]; simp [hc, hTiff.mpr heq, hTne, show T - 1 < T by omega]
            · simp [hc, hz, show ¬ (x 3).val < T by omega, show ¬ (x 3).val - 1 < T by omega,
                show x 3 ≠ (T : ZMod (2 * N)) from mt hTiff.mp hgt.ne']
        · rcases not_and_or.mp hc with h | h
          · simp [h]
          · rcases not_and_or.mp h with h | h <;> simp [h]
      · intro ν _ hne; exact hKillT ν (by fin_cases ν <;> first | exact absurd rfl hne | decide)
      · intro h; exact absurd (Finset.mem_univ 3) h
    · rw [if_neg (by decide), if_neg (by decide)]
      exact (Finset.sum_eq_zero fun ν _ => hKillT ν (by fin_cases ν <;> decide)).symm
    · rw [if_neg (by decide), if_neg (by decide)]
      exact (Finset.sum_eq_zero fun ν _ => hKillT ν (by fin_cases ν <;> decide)).symm
    · rw [if_neg (by decide), if_pos rfl, Finset.sum_eq_single (0 : Fin 4)]
      · have h0not : (0 : Fin 4) ∉ (dir1 3).1 := by decide
        rw [dif_pos h0not, show orientSign 0 (insert 0 (dir1 3).1) = 1 by unfold orientSign dir1; decide, Int.cast_one, one_mul]
        have hIns : (⟨insert 0 (dir1 3).1, card_insert_of_not_mem (dir1 3).2 h0not⟩ : Dir 2) = dir03 := by
          apply Subtype.ext; dsimp only; decide
        have hSub0 : (x - stepVec (isoL (2 * N)) 0) 0 = x 0 - 1 := by simp [stepVec]
        have hSubO : ∀ ρ : Fin 4, ρ ≠ 0 → (x - stepVec (isoL (2 * N)) 0) ρ = x ρ := fun ρ hρ => by simp [stepVec, hρ]
        have hEq1 : S₀ (⟨insert 0 (dir1 3).1, card_insert_of_not_mem (dir1 3).2 h0not⟩, x - stepVec (isoL (2 * N)) 0) =
            if (x 0 - 1).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then 1 else 0 := by
          dsimp only [S₀]; rw [hIns]; simp [hSub0, hSubO 1 (by decide), hSubO 2 (by decide), hSubO 3 (by decide)]
        have hEq2 : S₀ (⟨insert 0 (dir1 3).1, card_insert_of_not_mem (dir1 3).2 h0not⟩, x) =
            if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then 1 else 0 := by
          dsimp only [S₀]; rw [hIns]; simp
        rw [hEq1, hEq2]
        by_cases hc : x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T
        · by_cases hz : x 0 = 0
          · have hM1 : (x 0 - 1).val = 2 * N - 1 := by
              have h := zmod_neg_sub_val (N := N) (a := 0) (k := 1) (by omega) (by omega)
              simpa [hz] using h
            rw [hM1, show (x 0).val = 0 by rw [hz]; exact ZMod.val_zero]
            simp [hc, hz, hRne.symm, show ¬ (2 * N - 1) < R by omega, show (0 : ℕ) < R by omega]
          · have hRiff : x 0 = (R : ZMod (2 * N)) ↔ (x 0).val = R :=
              ⟨fun h => by rw [h]; change ((R : ZMod (2 * N))).val = R; exact ZMod.val_natCast_of_lt (by omega),
               fun h => by rw [← h, ZMod.natCast_zmod_val]⟩
            rw [zmod_sub_one_val hz]
            rcases lt_trichotomy (x 0).val R with hlt | heq | hgt
            · simp [hc, hz, hlt, show (x 0).val - 1 < R by omega, show x 0 ≠ (R : ZMod (2 * N)) from mt hRiff.mp hlt.ne]
            · rw [heq]; simp [hc, hRiff.mpr heq, show R - 1 < R by omega]
            · simp [hc, hz, show ¬ (x 0).val < R by omega, show ¬ (x 0).val - 1 < R by omega,
                show x 0 ≠ (R : ZMod (2 * N)) from mt hRiff.mp hgt.ne']
        · rcases not_and_or.mp hc with h | h
          · simp [h]
          · rcases not_and_or.mp h with h | h <;> simp [h]
      · intro ν _ hne; exact hKillT ν (by fin_cases ν <;> first | exact absurd rfl hne | decide)
      · intro h; exact absurd (Finset.mem_univ 0) h
  have hAdjJ : sdAdj ℝ (isoL (2 * N)) 0 Jzm.1.ofLp = 0 := by
    change sdAdj ℝ (isoL (2 * N)) 0 (rectLoopCurrent (2 * N) R T) = 0
    rw [hJeqS]; exact sdAdj_comp_sdAdj ℝ S₀
  have hLapΦ : hodgeLap1 ℝ (isoL (2 * N)) Φ.1.ofLp = Jzm.1.ofLp := congrArg (fun X : ZeroMean1 (isoL (2 * N)) => X.1.ofLp) hΦ
  have hLongZero : sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp) = 0 := by
    have h1 : sdAdj ℝ (isoL (2 * N)) 0 (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp)) = 0 := by
      have h0 : sdAdj ℝ (isoL (2 * N)) 0 (hodgeLap1 ℝ (isoL (2 * N)) Φ.1.ofLp) = 0 := by rw [hLapΦ, hAdjJ]
      simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, map_add, sdAdj_comp_sdAdj, add_zero] at h0
      exact h0
    have hDot : cochainDot ℝ (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp))
        (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp)) = 0 := by
      rw [cochainDot_sd_eq_sdAdj, h1]; unfold cochainDot; simp
    ext e; have hSq := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp) c)).mp hDot e (Finset.mem_univ e)
    exact mul_self_eq_zero.mp hSq
  have hAdjB₀ : sdAdj ℝ (isoL (2 * N)) 1 B₀ = rectLoopCurrent (2 * N) R T := by
    change sdAdj ℝ (isoL (2 * N)) 1 (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) = Jzm.1.ofLp
    rw [← hLapΦ]; simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, hLongZero, zero_add]
  have hNormB₀ : cochainDot ℝ B₀ B₀ ≤ (27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
    have hEq : cochainDot ℝ B₀ B₀ = spinWaveGreenForm (isoL (2 * N)) Jzm := by
      rw [spinWaveGreenForm_eq_of_solve (isoL (2 * N)) hΦ, inner_zeroMean1_eq_cochainDot]
      change cochainDot ℝ (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) =
        cochainDot ℝ Jzm.1.ofLp Φ.1.ofLp
      rw [cochainDot_sd_eq_sdAdj, show sdAdj ℝ (isoL (2 * N)) 1 (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) = Jzm.1.ofLp from hAdjB₀]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hEq]
    exact (spinWave_rect_perimeter_law (2 * N) R T (by omega) hR (by omega) hT (by omega) zero_lt_one 1).1
  refine ⟨restrictBox2 N (fold2 N B₀), ?_, ?_⟩
  · ext e
    rw [bdAdj_restrict_fold2 N hN B₀ e]
    have hSumAdj : sdAdj ℝ (isoL (2 * N)) 1 (fold2 N B₀) (embBoxCell N e) =
        ∑ g : Fin 4 → Bool, reflectCochain N g (rectLoopCurrent (2 * N) R T) (embBoxCell N e) := by
      have hLin : fold2 N B₀ = ∑ g : Fin 4 → Bool, reflectCochain N g B₀ := by ext p; simp [fold2]
      rw [hLin, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun g _ => by rw [sdAdj_reflectCochain, hAdjB₀]
    rw [hSumAdj, Finset.sum_eq_single (fun _ => false)]
    · have hId : reflectCochain N (fun _ => false) (rectLoopCurrent (2 * N) R T) (embBoxCell N e) =
          rectLoopCurrent (2 * N) R T (embBoxCell N e) := by
        unfold reflectCochain reflectSign reflectCell; simp
      rw [hId, boxRectLoopCurrent_apply N R T hR hRN hT hTN e]
      unfold rectLoopCurrent embBoxCell
      have hZval : ∀ μ : Fin 4, (((e.1.2 μ).val : ZMod (2 * N))).val = (e.1.2 μ).val := fun μ =>
        ZMod.val_natCast_of_lt (by have := (e.1.2 μ).isLt; dsimp only [isoL] at this; omega)
      have hZeq : ∀ (μ : Fin 4) (k : ℕ), k < N → (((e.1.2 μ).val : ZMod (2 * N)) = (k : ZMod (2 * N)) ↔ (e.1.2 μ).val = k) :=
        fun μ k hk => ⟨fun h => by have := congrArg ZMod.val h; rwa [hZval μ, ZMod.val_natCast_of_lt (by omega)] at this,
          fun h => by rw [h]⟩
      have hZzero : ∀ μ : Fin 4, (((e.1.2 μ).val : ZMod (2 * N)) = 0 ↔ (e.1.2 μ).val = 0) := fun μ =>
        ⟨fun h => by have := congrArg ZMod.val h; rwa [hZval μ, ZMod.val_zero] at this, fun h => by rw [h, Nat.cast_zero]⟩
      simp only [hZval, hZzero, hZeq 3 T hTN, hZeq 0 R hRN]
      split_ifs <;> norm_num
    · intro g _ hgNe
      obtain ⟨μ, hμg⟩ : ∃ μ : Fin 4, g μ = true := by
        by_contra h; push Not at h; exact hgNe (funext fun μ => Bool.eq_false_iff.mpr (h μ))
      unfold reflectCochain; refine mul_eq_zero_of_right _ ?_
      have hGeN : N ≤ ((reflectCell N g (embBoxCell N e)).2 μ).val := by
        dsimp only [reflectCell, embBoxCell]; rw [if_pos hμg]
        by_cases hm : μ ∈ e.1.1.1
        · rw [if_pos hm]; have hValid : (e.1.2 μ).val + 1 < N := e.2 μ hm
          have h := zmod_neg_sub_val (N := N) (a := (e.1.2 μ).val) (k := 2) (by omega) (by omega)
          norm_num at h; change (-((e.1.2 μ).val : ZMod (2 * N)) - 2).val ≥ N; rw [h]; omega
        · rw [if_neg hm]; have hLt : (e.1.2 μ).val < N := (e.1.2 μ).isLt
          have h := zmod_neg_sub_val (N := N) (a := (e.1.2 μ).val) (k := 1) (by omega) (by omega)
          norm_num at h; change (-((e.1.2 μ).val : ZMod (2 * N)) - 1).val ≥ N; rw [h]; omega
      have hNeSmall : ∀ k < N, (reflectCell N g (embBoxCell N e)).2 μ ≠ (k : ZMod (2 * N)) := fun k hk h0 => by
        have hGeN' := hGeN; rw [h0] at hGeN'
        have hV : ((k : ZMod (2 * N))).val = k := ZMod.val_natCast_of_lt (by omega)
        change ((k : ZMod (2 * N))).val ≥ N at hGeN'; omega
      have hNe0 : (reflectCell N g (embBoxCell N e)).2 μ ≠ 0 := by simpa using hNeSmall 0 (by omega)
      unfold rectLoopCurrent
      obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
      · simp [hNe0, hNeSmall R hRN, show ¬ ((reflectCell N g (embBoxCell N e)).2 0).val < R by omega]
      · simp [hNe0]
      · simp [hNe0]
      · simp [hNe0, hNeSmall T hTN, show ¬ ((reflectCell N g (embBoxCell N e)).2 3).val < T by omega]
    · intro h; exact absurd (Finset.mem_univ _) h
  · calc bDot ℝ (restrictBox2 N (fold2 N B₀)) (restrictBox2 N (fold2 N B₀))
        ≤ 16 * cochainDot ℝ B₀ B₀ := bDot_restrict_fold2_le N hN B₀
      _ ≤ 16 * ((27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hNormB₀ (by norm_num)
      _ = 108 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by ring

/-- **Variational Corollary:** For ANY 1-cochain `A` on `Λ_N` solving `d₁* (d₁ A) = J_{R×T}`,
the exact spin-wave energy `‖d₁ A‖₂²` is uniformly bounded by `108 (2R + 2T)`. -/
theorem boxSpinWaveEnergy_rect_le (N R T : ℕ) (hN : 2 ≤ N)
    (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N)
    {A : BCochain ℝ (isoL N) 1}
    (hA : bdAdj ℝ (isoL N) 1 (bd ℝ (isoL N) 1 A) = (fun e => (boxRectLoopCurrent N R T e : ℝ))) :
    bDot ℝ (bd ℝ (isoL N) 1 A) (bd ℝ (isoL N) 1 A) ≤ 108 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
  obtain ⟨B, hB, hBnorm⟩ := exists_boxRect_spinWave_bound N R T hN hR hRN hT hTN
  have hDiffAdj : bdAdj ℝ (isoL N) 1 (B - bd ℝ (isoL N) 1 A) = 0 := by
    rw [map_sub, hB, hA, sub_self]
  have hOrth : bDot ℝ (bd ℝ (isoL N) 1 A) (B - bd ℝ (isoL N) 1 A) = 0 := by
    rw [bDot_bd_eq_bdAdj, hDiffAdj]; unfold bDot; simp
  have hPyth : bDot ℝ B B = bDot ℝ (bd ℝ (isoL N) 1 A) (bd ℝ (isoL N) 1 A) +
      bDot ℝ (B - bd ℝ (isoL N) 1 A) (B - bd ℝ (isoL N) 1 A) := by
    conv_lhs => rw [show B = bd ℝ (isoL N) 1 A + (B - bd ℝ (isoL N) 1 A) by abel]
    rw [bDot_add_left, bDot_add_right, bDot_add_right, hOrth,
      bDot_comm ℝ (B - bd ℝ (isoL N) 1 A) (bd ℝ (isoL N) 1 A), hOrth]; ring
  linarith [bDot_nonneg (B - bd ℝ (isoL N) 1 A)]

end FoldingSpinWave

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
