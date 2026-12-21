/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.D4Polymer

/-!
# Coupled 4D Non-Abelian `SU(2)` Lattice Gauge Theory: Volume-Uniform Wilson-Loop Area Law

Proves the volume-uniform strong-coupling Wilson-loop area law for coupled 4D non-Abelian `SU(2)`
lattice gauge theory at nonzero isotropic coupling `β > 0` across all finite open boxes `L : Fin 4 → ℕ`:
rectangular `(0, 3)` Wilson loop with local 4D gauge invariance, `ℤ₂`-center half-hyperplane flip
yielding exact minimal-area vanishing (`R * T ≤ |C₀|`), exact boundary-cluster / polymer-ratio
expansion, volume-uniform Kotecký–Preiss deletion bound, exponential area decay
`|⟨W_{R × T}⟩_Λ(β)| ≤ exp(-σ(β) R T)` with explicit witness `β₀ > 0`, single-plaquette benchmark
`charRatio 1 β > 0`, and master summary theorem.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4Coupled
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
noncomputable section

/-! ### 1. Ordered Path Holonomies and Rectangular `(0, 3)` Wilson Loops -/

section WilsonLoop
variable {L : Fin 4 → ℕ}

def prodPath {n : ℕ} (f : Fin n → CompactSU 2) : CompactSU 2 :=
  (List.finRange n).foldl (fun acc i => acc * f i) 1

private lemma foldl_mul_left {α : Type*} (f : α → CompactSU 2) (l : List α) (a : CompactSU 2) :
    l.foldl (fun acc x => acc * f x) a = a * l.foldl (fun acc x => acc * f x) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, one_mul]; rw [ih (a * f x), ih (f x), mul_assoc]

lemma prodPath_zero (f : Fin 0 → CompactSU 2) : prodPath f = 1 := rfl
lemma prodPath_succ {n : ℕ} (f : Fin (n + 1) → CompactSU 2) : prodPath f = f 0 * prodPath (fun i : Fin n => f i.succ) := by
  unfold prodPath; rw [List.finRange_succ, List.foldl_cons, one_mul, List.foldl_map]
  exact foldl_mul_left (fun i : Fin n => f i.succ) (List.finRange n) (f 0)
lemma prodPath_one (f : Fin 1 → CompactSU 2) : prodPath f = f 0 := by rw [prodPath_succ, prodPath_zero, mul_one]
lemma prodPath_congr {n : ℕ} {f g : Fin n → CompactSU 2} (h : ∀ i, f i = g i) : prodPath f = prodPath g := congrArg prodPath (funext h)

lemma continuous_prodPath {α : Type*} [TopologicalSpace α] :
    ∀ {n : ℕ} {f : Fin n → α → CompactSU 2}, (∀ i, Continuous (f i)) → Continuous (fun x => prodPath fun i => f i x)
  | 0, _, _ => continuous_const
  | _ + 1, _, hf => by simp_rw [prodPath_succ]; exact (hf 0).mul (continuous_prodPath fun i => hf i.succ)

lemma prodPath_gauge_telescope : ∀ {n : ℕ} (g : Fin (n + 1) → CompactSU 2) (u : Fin n → CompactSU 2),
    prodPath (fun i => g i.castSucc * u i * (g i.succ)⁻¹) = g 0 * prodPath u * (g (Fin.last n))⁻¹
  | 0, g, _ => by simp [prodPath_zero]
  | n + 1, g, u => by
    rw [prodPath_succ, prodPath_succ u]
    have ih := prodPath_gauge_telescope (fun i : Fin (n + 1) => g i.succ) (fun i : Fin n => u i.succ)
    change g 0 * u 0 * (g (Fin.succ 0))⁻¹ * prodPath (fun i : Fin n => g i.castSucc.succ * u i.succ * (g i.succ.succ)⁻¹) = _
    rw [ih, show (Fin.last n).succ = Fin.last (n + 1) from rfl]; group

lemma prodPath_center_flip {c : CompactSU 2} (hc : ∀ x, c * x = x * c) :
    ∀ {n : ℕ} (i₀ : Fin n) (u : Fin n → CompactSU 2), prodPath (fun i => if i = i₀ then c * u i else u i) = c * prodPath u
  | 0, i₀, _ => i₀.elim0
  | n + 1, i₀, u => by
    rw [prodPath_succ, prodPath_succ u]; refine Fin.cases ?_ ?_ i₀
    · simp only [↓reduceIte, Fin.succ_ne_zero, mul_assoc]
    · intro j; simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, Fin.succ_inj]
      rw [prodPath_center_flip hc j (fun i => u i.succ), ← mul_assoc, ← hc (u 0), mul_assoc]

def site03 (x : Fin (L 0 + 1)) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (t : Fin (L 3 + 1)) : Site4D L
  | ⟨0, _⟩ => x | ⟨1, _⟩ => y₀ | ⟨2, _⟩ => z₀ | ⟨3, _⟩ => t
def rectLink0 {R : ℕ} (hR : R ≤ L 0) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (x : Fin R) (t : Fin (L 3 + 1)) : Link4D L :=
  ⟨0, ⟨site03 (Fin.castLE hR x).castSucc y₀ z₀ t, (Fin.castLE hR x).2⟩⟩
def rectLink3 {T : ℕ} (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (x : Fin (L 0 + 1)) (t : Fin T) : Link4D L :=
  ⟨3, ⟨site03 x y₀ z₀ (Fin.castLE hT t).castSucc, (Fin.castLE hT t).2⟩⟩

/-- Ordered boundary holonomy and fundamental `R × T` Wilson loop in the `(0, 3)` plane. -/
def rectLoopHol4D {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D L) : CompactSU 2 :=
  prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x 0)) * prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) *
  (prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)))⁻¹ * (prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ 0 t)))⁻¹

def wilsonLoop4D {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D L) : ℝ :=
  ((rectLoopHol4D hR hT y₀ z₀ U).1.trace).re / 2

def rectLoopEdges4D {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) : Finset (Link4D L) :=
  ((Finset.univ : Finset (Fin R)).image fun x => rectLink0 hR y₀ z₀ x 0) ∪
  ((Finset.univ : Finset (Fin T)).image fun t => rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t) ∪
  ((Finset.univ : Finset (Fin R)).image fun x => rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩) ∪
  ((Finset.univ : Finset (Fin T)).image fun t => rectLink3 hT y₀ z₀ 0 t)

lemma card_rectLoopEdges4D_le {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    (rectLoopEdges4D hR hT y₀ z₀).card ≤ 2 * (R + T) := by
  have hI : ∀ {n : ℕ} (f : Fin n → Link4D L), ((Finset.univ : Finset (Fin n)).image f).card ≤ n := fun _ => Finset.card_image_le.trans (by simp)
  unfold rectLoopEdges4D
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (hI _) (hI _))) (hI _))) (hI _)).trans (by omega))

lemma continuous_wilsonLoop4D {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    Continuous (wilsonLoop4D hR hT y₀ z₀) := by
  have hHol : Continuous (rectLoopHol4D hR hT y₀ z₀) :=
    (((continuous_prodPath fun x => continuous_apply (rectLink0 hR y₀ z₀ x 0)).mul
      (continuous_prodPath fun t => continuous_apply (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t))).mul
      (continuous_prodPath fun x => continuous_apply (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)).inv).mul
      (continuous_prodPath fun t => continuous_apply (rectLink3 hT y₀ z₀ 0 t)).inv
  rw [show wilsonLoop4D hR hT y₀ z₀ = fun U => su2CharOnGroup 1 (rectLoopHol4D hR hT y₀ z₀ U) / 2 from funext fun U => by simp [wilsonLoop4D, su2CharOnGroup_one]]
  exact ((continuous_su2CharOnGroup 1).comp hHol).div_const 2

lemma abs_wilsonLoop4D_le_one {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D L) :
    |wilsonLoop4D hR hT y₀ z₀ U| ≤ 1 := by
  have h1 := abs_su2CharOnGroup_le 1 (rectLoopHol4D hR hT y₀ z₀ U)
  rw [su2CharOnGroup_one] at h1; norm_num at h1; unfold wilsonLoop4D; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

lemma wilsonLoop4D_eq_of_eq_on_edges {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    {U V : Config4D L} (h : ∀ e ∈ rectLoopEdges4D hR hT y₀ z₀, U e = V e) : wilsonLoop4D hR hT y₀ z₀ U = wilsonLoop4D hR hT y₀ z₀ V := by
  unfold wilsonLoop4D rectLoopHol4D; congr 3
  rw [prodPath_congr fun x => h _ (by simp [rectLoopEdges4D]), prodPath_congr fun t => h _ (by simp [rectLoopEdges4D]),
    prodPath_congr fun x => h _ (by simp [rectLoopEdges4D]), prodPath_congr fun t => h _ (by simp [rectLoopEdges4D])]

private lemma prodPath_rectLink0_gauge {R : ℕ} (hR : R ≤ L 0) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    (t : Fin (L 3 + 1)) (g : GaugeTransform4D L) (U : Config4D L) :
    prodPath (fun x : Fin R => gaugeAct4D g U (rectLink0 hR y₀ z₀ x t)) =
      g (site03 0 y₀ z₀ t) * prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x t)) * (g (site03 ⟨R, Nat.lt_succ_of_le hR⟩ y₀ z₀ t))⁻¹ := by
  refine (prodPath_congr fun x => ?_).trans (prodPath_gauge_telescope (fun i : Fin (R + 1) =>
    g (site03 (Fin.castLE (Nat.succ_le_succ hR) i) y₀ z₀ t)) (fun i => U (rectLink0 hR y₀ z₀ i t)))
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg g (congrArg (fun a => site03 a y₀ z₀ t) (Fin.ext rfl))) rfl)
    (congrArg (fun s => (g s)⁻¹) (funext fun ρ => by fin_cases ρ <;> exact Fin.ext (by simp [stepSite, site03])))

private lemma prodPath_rectLink3_gauge {T : ℕ} (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    (x : Fin (L 0 + 1)) (g : GaugeTransform4D L) (U : Config4D L) :
    prodPath (fun t : Fin T => gaugeAct4D g U (rectLink3 hT y₀ z₀ x t)) =
      g (site03 x y₀ z₀ 0) * prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ x t)) * (g (site03 x y₀ z₀ ⟨T, Nat.lt_succ_of_le hT⟩))⁻¹ := by
  refine (prodPath_congr fun t => ?_).trans (prodPath_gauge_telescope (fun i : Fin (T + 1) =>
    g (site03 x y₀ z₀ (Fin.castLE (Nat.succ_le_succ hT) i))) (fun i => U (rectLink3 hT y₀ z₀ x i)))
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg g (congrArg (site03 x y₀ z₀) (Fin.ext rfl))) rfl)
    (congrArg (fun s => (g s)⁻¹) (funext fun ρ => by fin_cases ρ <;> exact Fin.ext (by simp [stepSite, site03])))

/-- Exact local 4D `SU(2)` gauge invariance of the `R × T` Wilson loop. -/
theorem wilsonLoop4D_gauge_invariant {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    (g : GaugeTransform4D L) (U : Config4D L) : wilsonLoop4D hR hT y₀ z₀ (gaugeAct4D g U) = wilsonLoop4D hR hT y₀ z₀ U := by
  have hConj : rectLoopHol4D hR hT y₀ z₀ (gaugeAct4D g U) = g (site03 0 y₀ z₀ 0) * rectLoopHol4D hR hT y₀ z₀ U * (g (site03 0 y₀ z₀ 0))⁻¹ := by
    unfold rectLoopHol4D; rw [prodPath_rectLink0_gauge, prodPath_rectLink3_gauge, prodPath_rectLink0_gauge, prodPath_rectLink3_gauge]; group
  unfold wilsonLoop4D; rw [hConj, ← su2CharOnGroup_one, su2CharOnGroup_conj, su2CharOnGroup_one]

/-- Normalized coupled 4D `SU(2)` Wilson-loop expectation `⟨W_{R × T}⟩_Λ(β)`. -/
def wilsonExpect4D (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) : ℝ :=
  (∫ U, wilsonLoop4D hR hT y₀ z₀ U * boltzmann4D β U ∂(μConfig4D L)) / partitionFn4D L β

end WilsonLoop

/-! ### 2. `ℤ₂`-Center Half-Hyperplane Flip and Exact Minimal-Area Vanishing (`R * T ≤ |C₀|`) -/

section CenterFlip
variable {L : Fin 4 → ℕ}

def su2NegOne : CompactSU 2 := su2Torus Real.pi
lemma su2NegOne_val : su2NegOne.1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2NegOne, su2Torus, Complex.exp_neg, Complex.exp_pi_mul_I]
lemma su2NegOne_mul_comm (g : CompactSU 2) : su2NegOne * g = g * su2NegOne :=
  Subtype.ext (by change su2NegOne.1 * g.1 = g.1 * su2NegOne.1; rw [su2NegOne_val]; simp)
lemma su2NegOne_mul_self : su2NegOne * su2NegOne = 1 :=
  Subtype.ext (by change su2NegOne.1 * su2NegOne.1 = 1; rw [su2NegOne_val]; simp)
lemma su2NegOne_inv : su2NegOne⁻¹ = su2NegOne := inv_eq_of_mul_eq_one_right su2NegOne_mul_self
lemma trace_re_su2NegOne_mul (g : CompactSU 2) : ((su2NegOne * g).1.trace).re = -((g.1.trace).re) := by
  change ((su2NegOne.1 * g.1).trace).re = -((g.1.trace).re); rw [su2NegOne_val, neg_mul, one_mul, Matrix.trace_neg, Complex.neg_re]

/-- `ℤ₂`-center half-hyperplane link flip multiplying every `0`-link with `x₀ = i` and `x₃ ≤ j` by `-I₂`. -/
def centerFlip4D (i j : ℕ) (U : Config4D L) : Config4D L :=
  fun e => if e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j then su2NegOne * U e else U e
private lemma measurable_centerFlip4D (i j : ℕ) : Measurable (centerFlip4D (L := L) i j) :=
  measurable_pi_lambda _ fun e => by
    change Measurable fun U : Config4D L => if e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j then su2NegOne * U e else U e
    by_cases h : e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j
    · simp only [if_pos h]; exact ((continuous_const.mul continuous_id).measurable).comp (measurable_pi_apply e)
    · simp only [if_neg h]; exact measurable_pi_apply e
def centerFlipEquiv4D (i j : ℕ) : Config4D L ≃ᵐ Config4D L where
  toFun := centerFlip4D i j; invFun := centerFlip4D i j
  left_inv := fun U => funext fun e => by unfold centerFlip4D; split_ifs; (rw [← mul_assoc, su2NegOne_mul_self, one_mul]); rfl
  right_inv := fun U => funext fun e => by unfold centerFlip4D; split_ifs; (rw [← mul_assoc, su2NegOne_mul_self, one_mul]); rfl
  measurable_toFun := measurable_centerFlip4D i j; measurable_invFun := measurable_centerFlip4D i j
lemma measurePreserving_centerFlipEquiv4D (i j : ℕ) : MeasurePreserving (centerFlipEquiv4D (L := L) i j) (μConfig4D L) (μConfig4D L) :=
  measurePreserving_pi _ _ (f := fun (e : Link4D L) (u : CompactSU 2) => if e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j then su2NegOne * u else u) fun e => by
    by_cases h : e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j
    · simp only [if_pos h]; exact measurePreserving_mul_left su2HaarMeasure su2NegOne
    · simp only [if_neg h]; exact MeasurePreserving.id su2HaarMeasure

lemma wilsonLoop4D_centerFlip4D {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    (i : Fin R) (j : Fin T) (U : Config4D L) : wilsonLoop4D hR hT y₀ z₀ (centerFlip4D i.1 j.1 U) = -wilsonLoop4D hR hT y₀ z₀ U := by
  have hBot : prodPath (fun x : Fin R => centerFlip4D i.1 j.1 U (rectLink0 hR y₀ z₀ x 0)) = su2NegOne * prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x 0)) := by
    rw [← prodPath_center_flip su2NegOne_mul_comm i]; exact prodPath_congr fun x => by
      simp only [centerFlip4D, rectLink0, site03, Fin.val_zero, Nat.zero_le, and_true, true_and, Fin.val_castSucc, Fin.val_castLE]
      by_cases hx : x = i; (subst hx; simp); simp [show x.1 ≠ i.1 from fun h => hx (Fin.ext h), hx]
  have hTop : prodPath (fun x : Fin R => centerFlip4D i.1 j.1 U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) =
      prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) := prodPath_congr fun _ => by simp [centerFlip4D, rectLink0, site03, show ¬ T ≤ j.1 by omega]
  have h3 : ∀ x0 : Fin (L 0 + 1), prodPath (fun t : Fin T => centerFlip4D i.1 j.1 U (rectLink3 hT y₀ z₀ x0 t)) =
      prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ x0 t)) := fun _ => prodPath_congr fun _ => by simp [centerFlip4D, rectLink3]
  have hHol : rectLoopHol4D hR hT y₀ z₀ (centerFlip4D i.1 j.1 U) = su2NegOne * rectLoopHol4D hR hT y₀ z₀ U := by
    unfold rectLoopHol4D; rw [hBot, hTop, h3, h3]; group
  unfold wilsonLoop4D; rw [hHol, trace_re_su2NegOne_mul, neg_div]

/-- Every plaquette outside the `(0, 3)`-fiber at `(x₀ = i, x₃ = j)` is invariant under `centerFlip4D i j`. -/
lemma plaqHol4D_centerFlip4D_eq (i j : ℕ) (U : Config4D L) {p : Plaq4D L}
    (hNotFiber : ¬ (p.1 = 0 ∧ p.2.1 = 3 ∧ (p.2.2.1 0).1 = i ∧ (p.2.2.1 3).1 = j)) : plaqHol4D (centerFlip4D i j U) p = plaqHol4D U p := by
  have hCancel : ∀ a b c d : CompactSU 2, (su2NegOne * a) * b * (su2NegOne * c)⁻¹ * d⁻¹ = a * b * c⁻¹ * d⁻¹ := fun a b c d => by
    rw [mul_inv_rev, su2NegOne_inv, show (su2NegOne * a) * b * (c⁻¹ * su2NegOne) * d⁻¹ = (su2NegOne * (a * b * c⁻¹)) * su2NegOne * d⁻¹ by group,
      su2NegOne_mul_comm, mul_assoc, mul_assoc, ← mul_assoc su2NegOne su2NegOne, su2NegOne_mul_self, one_mul]
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  unfold plaqHol4D centerFlip4D; dsimp only [plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4]
  fin_cases μ <;> fin_cases ν <;> simp at hlt hNotFiber ⊢
  · by_cases h : (v 0).1 = i ∧ (v 3).1 ≤ j <;> simp only [stepSite, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), h, and_self, ↓reduceIte]; exact hCancel _ _ _ _
  · by_cases h : (v 0).1 = i ∧ (v 3).1 ≤ j <;> simp only [stepSite, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), h, and_self, ↓reduceIte]; exact hCancel _ _ _ _
  · simp only [stepSite, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3), Function.update_self]
    by_cases hv0 : (v 0).1 = i
    · rcases lt_or_gt_of_ne (hNotFiber hv0) with hltj | hgtj
      · simp only [hv0, hltj.le, show (v 3).1 + 1 ≤ j by omega, and_self, ↓reduceIte]; exact hCancel _ _ _ _
      · simp only [hv0, show ¬ (v 3).1 ≤ j by omega, show ¬ (v 3).1 + 1 ≤ j by omega, and_false, ↓reduceIte]
    · simp only [hv0, false_and, ↓reduceIte]

def wilsonClusterInt4D {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) (C₀ : Finset (Plaq4D L)) : ℝ :=
  ∫ U, wilsonLoop4D hR hT y₀ z₀ U * (∏ p ∈ C₀, plaqPerturb β (plaqHol4D U p)) ∂(μConfig4D L)

lemma abs_wilsonClusterInt4D_le {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    {β : ℝ} (hβ : 0 ≤ β) (C₀ : Finset (Plaq4D L)) : |wilsonClusterInt4D hR hT y₀ z₀ β C₀| ≤ (Real.exp (2 * β) - 1) ^ C₀.card := by
  have hint := integrable_of_continuous_config4D (L := L)
    ((continuous_wilsonLoop4D hR hT y₀ z₀).mul (continuous_finsetProd C₀ fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHol4D p)))
  calc |wilsonClusterInt4D hR hT y₀ z₀ β C₀|
      ≤ ∫ U, ‖wilsonLoop4D hR hT y₀ z₀ U * (∏ p ∈ C₀, plaqPerturb β (plaqHol4D U p))‖ ∂(μConfig4D L) := (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ C₀.card ∂(μConfig4D L) := integral_mono hint.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (abs_wilsonLoop4D_le_one hR hT y₀ z₀ U)).trans ?_
        rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le_exp_two_mul_sub_one hβ (plaqHol4D U p)
    _ = (Real.exp (2 * β) - 1) ^ C₀.card := by simp

/-- **Exact `ℤ₂`-center fiber vanishing** and **4D non-Abelian minimal-area theorem (`R * T ≤ |C₀|`)**. -/
theorem wilsonClusterInt4D_eq_zero_of_missing_fiber {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) (C₀ : Finset (Plaq4D L)) (i : Fin R) (j : Fin T)
    (hMiss : ∀ p ∈ C₀, ¬ (p.1 = 0 ∧ p.2.1 = 3 ∧ (p.2.2.1 0).1 = i.1 ∧ (p.2.2.1 3).1 = j.1)) : wilsonClusterInt4D hR hT y₀ z₀ β C₀ = 0 := by
  have hInv := (measurePreserving_centerFlipEquiv4D (L := L) i.1 j.1).integral_comp'
    (g := fun U => wilsonLoop4D hR hT y₀ z₀ U * ∏ p ∈ C₀, plaqPerturb β (plaqHol4D U p))
  have hNeg : ∫ U, wilsonLoop4D hR hT y₀ z₀ (centerFlip4D i.1 j.1 U) * (∏ p ∈ C₀, plaqPerturb β (plaqHol4D (centerFlip4D i.1 j.1 U) p)) ∂(μConfig4D L) =
      -wilsonClusterInt4D hR hT y₀ z₀ β C₀ := by
    rw [wilsonClusterInt4D, ← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [wilsonLoop4D_centerFlip4D hR hT y₀ z₀ i j U,
      Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb β) (plaqHol4D_centerFlip4D_eq i.1 j.1 U (hMiss p hp)), neg_mul]
  change _ = wilsonClusterInt4D hR hT y₀ z₀ β C₀ at hInv
  rw [show (centerFlipEquiv4D i.1 j.1 : Config4D L → Config4D L) = centerFlip4D i.1 j.1 from rfl, hNeg] at hInv; linarith

theorem area_le_card_of_wilsonClusterInt4D_ne_zero {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) {C₀ : Finset (Plaq4D L)} (hne : wilsonClusterInt4D hR hT y₀ z₀ β C₀ ≠ 0) : R * T ≤ C₀.card := by
  have hHit : ∀ ab : Fin R × Fin T, ∃ p ∈ C₀, (p.2.2.1 0).1 = ab.1.1 ∧ (p.2.2.1 3).1 = ab.2.1 := fun ⟨i, j⟩ => by
    by_contra hNo; push Not at hNo
    exact hne (wilsonClusterInt4D_eq_zero_of_missing_fiber hR hT y₀ z₀ β C₀ i j fun p hp h => hNo p hp h.2.2.1 h.2.2.2)
  let f : Fin R × Fin T → Plaq4D L := fun ab => Classical.choose (hHit ab)
  have hInj : Set.InjOn f (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq => by
    have h1 := (Classical.choose_spec (hHit (i₁, j₁))).2; have h2 := (Classical.choose_spec (hHit (i₂, j₂))).2
    have hEq' : Classical.choose (hHit (i₁, j₁)) = Classical.choose (hHit (i₂, j₂)) := hEq
    exact Prod.ext (Fin.ext (by rw [← h1.1, hEq', h2.1])) (Fin.ext (by rw [← h1.2, hEq', h2.2]))
  simpa using Finset.card_le_card_of_injOn f (fun ab _ => (Classical.choose_spec (hHit ab)).1) hInj

end CenterFlip

/-! ### 3. Exact Boundary-Cluster Polymer Expansion and Volume-Uniform 4D Area Law -/

section AreaLaw
variable {L : Fin 4 → ℕ}

def bdryClusters4D (B : Finset (Link4D L)) : Finset (Finset (Plaq4D L)) := by
  classical exact (Finset.univ : Finset (Plaq4D L)).powerset.filter (fun C₀ => ∀ q ∈ C₀, reachIn4D B C₀ q)
def forbiddenPolymers4D (B : Finset (Link4D L)) (C₀ : Finset (Plaq4D L)) : Finset (Finset (Plaq4D L)) := by
  classical exact (PolymerBox4D L).filter (fun γ => ∃ p ∈ γ, (∃ e ∈ B, e ∈ plaq4DEdges p) ∨ ∃ q ∈ C₀, plaqSharesEdge4D p q)
def validExt4D (B : Finset (Link4D L)) (C₀ : Finset (Plaq4D L)) : Finset (Finset (Finset (Plaq4D L))) := by
  classical exact (PolymerBox4D L \ forbiddenPolymers4D B C₀).powerset.filter (IsCompatible (@incompat4D L))

lemma mem_bdryClusters4D_iff {B : Finset (Link4D L)} {C₀ : Finset (Plaq4D L)} : C₀ ∈ bdryClusters4D B ↔ ∀ q ∈ C₀, reachIn4D B C₀ q := by classical simp [bdryClusters4D]
lemma mem_forbiddenPolymers4D_iff {B : Finset (Link4D L)} {C₀ γ : Finset (Plaq4D L)} :
    γ ∈ forbiddenPolymers4D B C₀ ↔ γ ∈ PolymerBox4D L ∧ ∃ p ∈ γ, (∃ e ∈ B, e ∈ plaq4DEdges p) ∨ ∃ q ∈ C₀, plaqSharesEdge4D p q := by classical simp [forbiddenPolymers4D]
private lemma mem_validExt4D_iff {B : Finset (Link4D L)} {C₀ : Finset (Plaq4D L)} {Γ : Finset (Finset (Plaq4D L))} :
    Γ ∈ validExt4D B C₀ ↔ (∀ γ ∈ Γ, γ ∈ PolymerBox4D L ∧ γ ∉ forbiddenPolymers4D B C₀) ∧ IsCompatible (@incompat4D L) Γ := by classical simp [validExt4D, Finset.subset_iff]
private lemma mem_bdryComponent4D_iff {B : Finset (Link4D L)} {S : Finset (Plaq4D L)} {x : Plaq4D L} : x ∈ bdryComponent4D B S ↔ x ∈ S ∧ reachIn4D B S x := by classical unfold bdryComponent4D; simp
private lemma bdryComponent4D_subset (B : Finset (Link4D L)) (S : Finset (Plaq4D L)) : bdryComponent4D B S ⊆ S := fun _ hx => (mem_bdryComponent4D_iff.mp hx).1

private lemma bdryComponent_mem_bdryClusters (B : Finset (Link4D L)) (S : Finset (Plaq4D L)) : bdryComponent4D B S ∈ bdryClusters4D B :=
  mem_bdryClusters4D_iff.mpr fun q hq => by
    rcases mem_bdryComponent4D_iff.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
    refine ⟨r, mem_bdryComponent4D_iff.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b hra hab ih => exact ih.tail ⟨mem_bdryComponent4D_iff.mpr ⟨hab.1, r, hrS, hrB, hra⟩, mem_bdryComponent4D_iff.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩

private lemma bdryComponent_eq_of_disjoint_union {B : Finset (Link4D L)} {C₀ S' : Finset (Plaq4D L)}
    (hC₀ : C₀ ∈ bdryClusters4D B) (hNoB : ∀ p ∈ S', ∀ e ∈ B, e ∉ plaq4DEdges p) (hNoC : ∀ p ∈ S', ∀ q ∈ C₀, ¬ plaqSharesEdge4D p q) :
    bdryComponent4D B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S' := by
  refine ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (plaqSharesEdge4D_refl p)⟩
  ext q; rw [mem_bdryComponent4D_iff]; constructor
  · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
    have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
    induction hrq with
    | refl => exact hrC
    | @tail a b _ hab ih => exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (plaqSharesEdge4D_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC₀ q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

private lemma wilsonNum4D_eq_sum_bdryClusters {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) :
    (∫ U, wilsonLoop4D hR hT y₀ z₀ U * boltzmann4D β U ∂(μConfig4D L)) = (plaqCharCoeff 0 β) ^ Fintype.card (Plaq4D L) *
      ∑ C₀ ∈ bdryClusters4D (rectLoopEdges4D hR hT y₀ z₀), wilsonClusterInt4D hR hT y₀ z₀ β C₀ * ∑ Γ ∈ validExt4D (rectLoopEdges4D hR hT y₀ z₀) C₀, ∏ γ ∈ Γ, polymerActivity4D β γ := by
  set B := rectLoopEdges4D hR hT y₀ z₀
  simp_rw [show ∀ U : Config4D L, wilsonLoop4D hR hT y₀ z₀ U * boltzmann4D β U = (plaqCharCoeff 0 β) ^ Fintype.card (Plaq4D L) *
    ∑ S ∈ (Finset.univ : Finset (Plaq4D L)).powerset, wilsonLoop4D hR hT y₀ z₀ U * ∏ p ∈ S, plaqPerturb β (plaqHol4D U p) from fun U => by rw [boltzmann4D_eq_charCoeff_mul_sum, mul_left_comm, Finset.mul_sum]]
  rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D L)).powerset (f := fun S U => wilsonLoop4D hR hT y₀ z₀ U * ∏ p ∈ S, plaqPerturb β (plaqHol4D U p))
    fun S _ => integrable_of_continuous_config4D ((continuous_wilsonLoop4D hR hT y₀ z₀).mul (continuous_finsetProd S fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHol4D p)))]
  refine congrArg (_ * ·) ?_; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := bdryClusters4D B) (t := validExt4D B) (f := fun x => wilsonClusterInt4D hR hT y₀ z₀ β x.1 * ∏ γ ∈ x.2, polymerActivity4D β γ)]
  refine Finset.sum_nbij' (fun S => ⟨bdryComponent4D B S, components4D (S \ bdryComponent4D B S)⟩) (fun x => x.1 ∪ x.2.biUnion id)
    ?_ (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
  · intro S _; rcases Finset.mem_filter.mp (components4D_mem_valid (S \ bdryComponent4D B S)) with ⟨hSub, hComp⟩; rw [Finset.mem_powerset] at hSub
    refine Finset.mem_sigma.mpr ⟨bdryComponent_mem_bdryClusters B S, mem_validExt4D_iff.mpr ⟨fun γ hγ => ⟨hSub hγ, fun hForb => ?_⟩, hComp⟩⟩
    rcases mem_forbiddenPolymers4D_iff.mp hForb with ⟨_, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
      exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComponent4D_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
    · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
      rcases mem_bdryComponent4D_iff.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
      exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComponent4D_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, plaqSharesEdge4D_symm hSh⟩⟩)
  · intro S _; rw [biUnion_components4D]; exact Finset.union_sdiff_of_subset (bdryComponent4D_subset B S)
  · rintro ⟨C₀, Γ⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩; rcases mem_validExt4D_iff.mp hΓ with ⟨hSub, hComp⟩
    have hΓValid : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => (hSub γ hγ).1, hComp⟩
    obtain ⟨hBC, hDisj⟩ := bdryComponent_eq_of_disjoint_union (S' := Γ.biUnion id) hC₀
      (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
      (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
    refine Sigma.ext hBC (heq_of_eq ?_)
    change components4D ((C₀ ∪ Γ.biUnion id) \ bdryComponent4D B (C₀ ∪ Γ.biUnion id)) = Γ
    rw [hBC, Finset.union_sdiff_cancel_left hDisj, components4D_biUnion hΓValid]
  · intro S _; set C₀ := bdryComponent4D B S; set S' := S \ C₀
    have hEdgeDisj : Disjoint (B ∪ plaqSetEdges C₀) (plaqSetEdges S') := Finset.disjoint_left.mpr fun e he1 he2 => by
      rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
      · exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComponent4D_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
      · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases mem_bdryComponent4D_iff.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComponent4D_iff.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
    simp_rw [show ∀ U : Config4D L, wilsonLoop4D hR hT y₀ z₀ U * (∏ p ∈ S, plaqPerturb β (plaqHol4D U p)) =
      (wilsonLoop4D hR hT y₀ z₀ U * ∏ p ∈ C₀, plaqPerturb β (plaqHol4D U p)) * ∏ p ∈ S', plaqPerturb β (plaqHol4D U p) from fun U => by
      rw [← Finset.union_sdiff_of_subset (bdryComponent4D_subset B S), Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
    rw [integral_mul_of_disjoint_linkDeps (B ∪ plaqSetEdges C₀) (f := fun U => wilsonLoop4D hR hT y₀ z₀ U * ∏ p ∈ C₀, plaqPerturb β (plaqHol4D U p))
      (g := fun U => ∏ p ∈ S', plaqPerturb β (plaqHol4D U p))
      (fun U V hUV => by rw [wilsonLoop4D_eq_of_eq_on_edges hR hT y₀ z₀ fun e he => hUV e (Finset.mem_union_left _ he)]; exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp =>
        congrArg (plaqPerturb β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
      (fun U V hUV => Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hEdgeDisj (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))]
    have hAct := integral_prod_plaqPerturb_eq_prod_activity β (components4D_mem_valid S'); rw [biUnion_components4D] at hAct; exact congrArg (_ * ·) hAct

/-- **Exact boundary-cluster / polymer-ratio decomposition of `⟨W_{R × T}⟩_Λ(β)`.** -/
theorem wilsonExpect4D_eq_sum_bdryClusters (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) :
    ((wilsonExpect4D L R T hR hT y₀ z₀ β : ℝ) : ℂ) = ∑ C₀ ∈ bdryClusters4D (rectLoopEdges4D hR hT y₀ z₀),
      (wilsonClusterInt4D hR hT y₀ z₀ β C₀ : ℂ) * (polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D (rectLoopEdges4D hR hT y₀ z₀) C₀) /
        polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L)) := by
  set B := rectLoopEdges4D hR hT y₀ z₀
  have hc0ne : ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D L) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (plaqCharCoeff_zero_pos β).ne')
  have hNumC : ((∫ U, wilsonLoop4D hR hT y₀ z₀ U * boltzmann4D β U ∂(μConfig4D L) : ℝ) : ℂ) = ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D L) *
      ∑ C₀ ∈ bdryClusters4D B, (wilsonClusterInt4D hR hT y₀ z₀ β C₀ : ℂ) * polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) := by
    rw [wilsonNum4D_eq_sum_bdryClusters hR hT y₀ z₀ β, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun C₀ _ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_sum, polymerZ]
    refine congrArg (_ * ·) (Finset.sum_congr (by classical ext Γ; simp [validExt4D, B]) fun Γ _ => ?_); rw [Complex.ofReal_prod]; rfl
  rw [wilsonExpect4D, Complex.ofReal_div, hNumC, partitionFn4D_eq_polymerZ, mul_div_mul_left _ _ hc0ne, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

/-- **Volume-uniform KP deletion-ratio bound:** `‖Z(Λ \ Forbidden(B, C₀)) / Z(Λ)‖ ≤ exp(|B| + |C₀|)`. -/
theorem forbidden_ratio_le_exp (L : Fin 4 → ℕ) (B : Finset (Link4D L)) (C₀ : Finset (Plaq4D L)) {β : ℝ}
    (hKP : KoteckyPreissCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (PolymerBox4D L)) :
    ‖polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) /
      polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L)‖ ≤ Real.exp ((B.card : ℝ) + (C₀.card : ℝ)) := by
  classical
  have hSubF : forbiddenPolymers4D B C₀ ⊆ PolymerBox4D L := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hSingle : ∀ q : Plaq4D L, ∑ γ ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) {q}, ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ 1 := fun q => by
    simpa using hKP.2 {q} (mem_PolymerBox4D.mpr ⟨Finset.singleton_nonempty q, fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩)
  let touchE : Link4D L → Finset (Finset (Plaq4D L)) := fun e => (PolymerBox4D L).filter (fun γ => ∃ p ∈ γ, e ∈ plaq4DEdges p)
  have hTouchE : ∀ e : Link4D L, ∑ γ ∈ touchE e, ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      have hSub : touchE e ⊆ closedNbhd (@incompat4D L) (PolymerBox4D L) {p₀} := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hBox, p, hpγ, hep⟩
        exact Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨p₀, Finset.mem_singleton_self p₀, p, hpγ, ⟨e, hep₀, hep⟩⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : forbiddenPolymers4D B C₀ ⊆ B.biUnion touchE ∪ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) := fun γ hγ => by
    rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hBox, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨q, Finset.mem_singleton_self q, p, hpγ, plaqSharesEdge4D_symm hSh⟩⟩⟩)
  have hnn : ∀ γ : Finset (Plaq4D L), 0 ≤ ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hSumLe : ∑ γ ∈ forbiddenPolymers4D B C₀, ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ (B.card : ℝ) + (C₀.card : ℝ) := by
    have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE) (s₂ := C₀.biUnion fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) (f := fun γ => ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ))
    have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) := Finset.sum_nonneg fun γ _ => hnn γ
    have hB : ∑ γ ∈ B.biUnion touchE, ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ (B.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
    have hC : ∑ γ ∈ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ (C₀.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)
  exact (polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKP hSubF).trans (Real.exp_le_exp.mpr hSumLe)

def su2CoupledDecayBase (β : ℝ) : ℝ := (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1)
def su2CoupledStringTension (β : ℝ) : ℝ := -Real.log (su2CoupledDecayBase β)
def InStrongCouplingWindow (β : ℝ) : Prop := 0 < β ∧ su2CoupledDecayBase β < 1

lemma su2CoupledStringTension_pos {β : ℝ} (hW : InStrongCouplingWindow β) : 0 < su2CoupledStringTension β := by
  have hpos : 0 < su2CoupledDecayBase β := mul_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)])
  unfold su2CoupledStringTension; linarith [Real.log_neg hpos hW.2]

private lemma kp_small_of_window {β : ℝ} (hW : InStrongCouplingWindow β) : 84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1 := by
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  have hExp4 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hq : ((2 : ℝ) ^ 25 * Real.exp 4) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) < 1 :=
    (show (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1) = ((2 : ℝ) ^ 25 * Real.exp 4) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) by rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]; ring) ▸ hW.2
  have h84 : (84 : ℝ) ≤ (2 : ℝ) ^ 25 * Real.exp 4 := by nlinarith [show (84 : ℝ) ≤ (2 : ℝ) ^ 25 by norm_num]
  nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20 * Real.exp 1) he2β]

/-- Explicit strong-coupling witness `β₀ > 0` with `InStrongCouplingWindow β₀` and `0 < σ(β₀)`. -/
theorem strongCouplingWindow_nonempty : ∃ β₀ : ℝ, InStrongCouplingWindow β₀ ∧ 0 < su2CoupledStringTension β₀ := by
  let β₀ : ℝ := Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) / 2
  have hinv : 0 < ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hq : su2CoupledDecayBase β₀ = 1 / 2 := by
    have hexp : Real.exp (2 * β₀) - 1 = ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by rw [show 2 * β₀ = Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) by ring, Real.exp_log (by linarith)]; ring
    unfold su2CoupledDecayBase; rw [hexp]; have hne : (2 : ℝ) ^ 45 * Real.exp 5 ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ 46 * Real.exp 5 = 2 * ((2 : ℝ) ^ 45 * Real.exp 5) by ring]; field_simp [hne]
  exact ⟨β₀, ⟨hβ0, by rw [hq]; norm_num⟩, su2CoupledStringTension_pos ⟨hβ0, by rw [hq]; norm_num⟩⟩

/-- **Volume-Uniform Coupled 4D Non-Abelian `SU(2)` Wilson-Loop Area Law:**
For every `β` in the strong-coupling window, every finite 4D box `L`, and every `R × T` Wilson
loop (`1 ≤ R ≤ L 0`, `1 ≤ T ≤ L 3`), `|⟨W_{R × T}⟩_Λ(β)| ≤ exp(-σ(β) · (R * T))`. -/
theorem wilsonExpect4D_area_law_uniform {β : ℝ} (hW : InStrongCouplingWindow β) (L : Fin 4 → ℕ) (R T : ℕ)
    (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    |wilsonExpect4D L R T hR hT y₀ z₀ β| ≤ Real.exp (-su2CoupledStringTension β * ((R * T : ℕ) : ℝ)) := by
  classical
  have hβ : 0 ≤ β := hW.1.le
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
  have hu0 : 0 ≤ u := by positivity
  have hSmall : 84 * u ≤ 1 := kp_small_of_window hW
  have hKP := koteckyPreissCond_su2_4d L hβ hSmall
  set B := rectLoopEdges4D hR hT y₀ z₀; set F := B.biUnion incidentPlaqs4D; set N := Fintype.card (Plaq4D L)
  have hBcard : B.card ≤ 2 * (R + T) := card_rectLoopEdges4D_le hR hT y₀ z₀
  have hFcard : F.card ≤ 12 * (R + T) := (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)).trans (by simp; omega)
  have hMain : |wilsonExpect4D L R T hR hT y₀ z₀ β| ≤ ∑ C₀ ∈ (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card),
      (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, wilsonExpect4D_eq_sum_bdryClusters L R T hR hT y₀ z₀ β]
    refine ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)).trans ?_
    rw [show ∑ C₀ ∈ bdryClusters4D B, ‖(wilsonClusterInt4D hR hT y₀ z₀ β C₀ : ℂ)‖ *
        ‖polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) / polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L)‖ =
      ∑ C₀ ∈ (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card), ‖(wilsonClusterInt4D hR hT y₀ z₀ β C₀ : ℂ)‖ *
        ‖polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) / polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L)‖ by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun C₀ _ => ?_
      by_cases hArea : R * T ≤ C₀.card
      · rw [if_pos hArea]
      · rw [if_neg hArea, show wilsonClusterInt4D hR hT y₀ z₀ β C₀ = 0 from by by_contra hne; exact hArea (area_le_card_of_wilsonClusterInt4D_ne_zero hR hT y₀ z₀ β hne)]; simp]
    exact Finset.sum_le_sum fun C₀ _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; have hBcast : (B.card : ℝ) ≤ 2 * ((R + T : ℕ) : ℝ) := by exact_mod_cast hBcard
      exact mul_le_mul (abs_wilsonClusterInt4D_le hR hT y₀ z₀ hβ C₀) ((forbidden_ratio_le_exp L B C₀ hKP).trans (Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _) (pow_nonneg he2β.le _)
  have hSubFC : (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card) ⊆ (Finset.Icc (R * T) N).biUnion (fun m => frontierClusters4D F m) := fun C₀ hC₀ => by
    rcases Finset.mem_filter.mp hC₀ with ⟨hBC, hArea⟩
    exact Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hArea, Finset.card_le_univ C₀⟩, mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq =>
      let ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩ := mem_bdryClusters4D_iff.mp hBC q hq; ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges hep⟩, hpq⟩⟩⟩
  have hDisjM : Set.PairwiseDisjoint (Finset.Icc (R * T) N : Set ℕ) (fun m => frontierClusters4D F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
  have hGeom : ∑ m ∈ Finset.Icc (R * T) N, u ^ m ≤ 2 * u ^ (R * T) := by
    by_cases hLe : R * T ≤ N
    · have hRe : ∑ m ∈ Finset.Icc (R * T) N, u ^ m = u ^ (R * T) * ∑ k ∈ Finset.range (N + 1 - R * T), u ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => R * T + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - R * T, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
      have h1 : (∑ k ∈ Finset.range (N + 1 - R * T), u ^ k) ≤ 2 := (geom_sum_range_le' hu0 (by linarith) _).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
      rw [hRe]; nlinarith [pow_nonneg hu0 (R * T)]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  set P₀ : ℝ := (2 : ℝ) ^ 12 * Real.exp 2
  have hP0_ge : 1 ≤ P₀ := by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num]
  have hSumBound : |wilsonExpect4D L R T hR hT y₀ z₀ β| ≤ 2 * P₀ ^ (R + T) * u ^ (R * T) := by
    refine ((hMain.trans (Finset.sum_le_sum_of_subset_of_nonneg hSubFC fun _ _ _ => mul_nonneg (pow_nonneg he2β.le _) (Real.exp_nonneg _))).trans_eq (Finset.sum_biUnion hDisjM)).trans ?_
    calc ∑ m ∈ Finset.Icc (R * T) N, ∑ C₀ ∈ frontierClusters4D F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ))
        ≤ ∑ m ∈ Finset.Icc (R * T) N, P₀ ^ (R + T) * u ^ m := Finset.sum_le_sum fun m _ => by
          calc ∑ C₀ ∈ frontierClusters4D F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ))
              = ((frontierClusters4D F m).card : ℝ) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
                rw [(mem_frontierClusters4D_iff.mp hC₀).1, Real.exp_add, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one, mul_comm ((R + T : ℕ) : ℝ) 2]; ring
            _ ≤ (((2 : ℝ) ^ 12) ^ (R + T) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) := mul_le_mul_of_nonneg_right (by
                have hc : (frontierClusters4D F m).card ≤ (2 ^ 12) ^ (R + T) * (2 ^ 20) ^ m := by rw [← pow_mul]; exact (card_frontierClusters4D_le m F).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hFcard))
                exact_mod_cast hc) (by positivity)
            _ = P₀ ^ (R + T) * u ^ m := by simp only [P₀, u]; rw [mul_pow, mul_pow, mul_pow]; ring
      _ = P₀ ^ (R + T) * ∑ m ∈ Finset.Icc (R * T) N, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ P₀ ^ (R + T) * (2 * u ^ (R * T)) := mul_le_mul_of_nonneg_left hGeom (by positivity)
      _ = 2 * P₀ ^ (R + T) * u ^ (R * T) := by ring
  have hqPos : 0 < su2CoupledDecayBase β := mul_pos (by positivity) he2β
  have hqEq : 2 * P₀ ^ 2 * u = su2CoupledDecayBase β := by simp only [P₀, u, su2CoupledDecayBase]; rw [mul_pow, ← Real.exp_nat_mul, show (5 : ℝ) = ((2 : ℕ) : ℝ) * 2 + 1 by norm_num, Real.exp_add]; ring
  calc |wilsonExpect4D L R T hR hT y₀ z₀ β| ≤ 2 * P₀ ^ (R + T) * u ^ (R * T) := hSumBound
    _ ≤ (2 : ℝ) ^ (R * T) * P₀ ^ (2 * (R * T)) * u ^ (R * T) := mul_le_mul_of_nonneg_right (mul_le_mul
          (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_pos hR1 hT1)) (pow_le_pow_right₀ hP0_ge (by nlinarith)) (by positivity) (by positivity)) (pow_nonneg hu0 _)
    _ = (su2CoupledDecayBase β) ^ (R * T) := by rw [pow_mul P₀ 2 (R * T), ← mul_pow, ← mul_pow, hqEq]
    _ = Real.exp (-su2CoupledStringTension β * ((R * T : ℕ) : ℝ)) := by unfold su2CoupledStringTension; rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hqPos]

end AreaLaw

/-! ### 4. Non-Vacuity Single-Plaquette Exact Benchmark & Master Summary Theorem -/

section BenchmarkAndMaster

def singlePlaqBox : Fin 4 → ℕ := ![1, 0, 0, 1]
def singlePlaq0 : Plaq4D singlePlaqBox := ⟨0, 3, ⟨fun _ => 0, by decide, by decide, by decide⟩⟩

private lemma link4D_eq {L : Fin 4 → ℕ} {e₁ e₂ : Link4D L} (hμ : e₁.1 = e₂.1)
    (hv : ∀ ρ : Fin 4, e₁.2.1 ρ = e₂.2.1 ρ) : e₁ = e₂ := by
  rcases e₁ with ⟨μ₁, ⟨v₁, _⟩⟩; rcases e₂ with ⟨μ₂, ⟨v₂, _⟩⟩; dsimp only at hμ hv; subst hμ
  exact congrArg (Sigma.mk _) (Subtype.ext (funext hv))

private lemma singlePlaq_unique (p : Plaq4D singlePlaqBox) : p = singlePlaq0 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  fin_cases μ <;> fin_cases ν <;> simp [singlePlaqBox] at hlt hμ hν
  have hv : v = fun _ => 0 := funext fun ρ => Fin.ext (by fin_cases ρ; exact congrArg Fin.val hμ; exact Nat.lt_one_iff.mp (v 1).2; exact Nat.lt_one_iff.mp (v 2).2; exact congrArg Fin.val hν)
  subst hv; rfl

private lemma integral_plaqHol_singlePlaq (f : CompactSU 2 → ℝ) (hf : Continuous f) :
    ∫ U, f (plaqHol4D U singlePlaq0) ∂(μConfig4D singlePlaqBox) = ∫ g, f g ∂su2HaarMeasure := by
  let e₀ := plaqEdge1 singlePlaq0
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.comp (continuous_plaqHol4D singlePlaq0)).continuousOn
  have hInt : Integrable (fun z => f (plaqHol4D ((splitLinkEquiv e₀).symm z) singlePlaq0))
      (su2HaarMeasure.prod (Measure.pi fun _ : {l : Link4D singlePlaqBox // l ≠ e₀} => su2HaarMeasure)) :=
    Integrable.of_bound ((hf.measurable.comp (measurable_plaqHol4D singlePlaq0)).comp (splitLinkEquiv e₀).symm.measurable).aestronglyMeasurable M (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
  rw [← (measurePreserving_splitLinkEquiv_symm e₀).integral_comp' (g := fun U => f (plaqHol4D U singlePlaq0)), integral_prod_symm _ hInt]
  have hInner : ∀ v : {l : Link4D singlePlaqBox // l ≠ e₀} → CompactSU 2,
      ∫ u, f (plaqHol4D ((splitLinkEquiv e₀).symm (u, v)) singlePlaq0) ∂su2HaarMeasure = ∫ g, f g ∂su2HaarMeasure := fun v => by
    have h12 := plaqEdge1_ne_edge2 singlePlaq0; have h13 := plaqEdge1_ne_edge3 singlePlaq0; have h14 := plaqEdge1_ne_edge4 singlePlaq0
    let B : CompactSU 2 := v ⟨plaqEdge2 singlePlaq0, h12.symm⟩ * (v ⟨plaqEdge3 singlePlaq0, h13.symm⟩)⁻¹ * (v ⟨plaqEdge4 singlePlaq0, h14.symm⟩)⁻¹
    simp_rw [show ∀ u : CompactSU 2, plaqHol4D ((splitLinkEquiv e₀).symm (u, v)) singlePlaq0 = u * B from fun u => by simp [plaqHol4D, splitLinkEquiv, e₀, h12.symm, h13.symm, h14.symm, B, mul_assoc]]
    exact integral_mul_right_eq_self (μ := su2HaarMeasure) f B
  simp_rw [hInner]; simp

/-- **Non-vacuity sanity check:** on `L₁ = (1, 0, 0, 1)`, `⟨W_{1 × 1}⟩_{L₁}(β) = charRatio 1 β > 0`. -/
theorem wilsonExpect4D_singlePlaq_eq_charRatio (β : ℝ) : wilsonExpect4D singlePlaqBox 1 1 (by decide) (by decide) 0 0 β = charRatio 1 β := by
  have huniv : (Finset.univ : Finset (Plaq4D singlePlaqBox)) = {singlePlaq0} := by ext p; simp [singlePlaq_unique p]
  have hBoltz : ∀ U : Config4D singlePlaqBox, boltzmann4D β U = linkWeight β (plaqHol4D U singlePlaq0) := fun U => by unfold boltzmann4D; rw [huniv, Finset.prod_singleton]
  have hLoop : ∀ U : Config4D singlePlaqBox, rectLoopHol4D (L := singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U = plaqHol4D U singlePlaq0 := fun U => by
    have hS : ∀ (hlt : (0 : Fin 4) < 3) (hμ : ((fun ρ : Fin 4 => (0 : Fin (singlePlaqBox ρ + 1))) 0).1 < singlePlaqBox 0)
        (hν : ((fun ρ : Fin 4 => (0 : Fin (singlePlaqBox ρ + 1))) 3).1 < singlePlaqBox 3),
        rectLoopHol4D (L := singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U = plaqHol4D U ⟨0, 3, ⟨fun _ => 0, hlt, hμ, hν⟩⟩ := fun hlt hμ hν => by
      unfold rectLoopHol4D; simp only [prodPath_one, plaqHol4D, plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4]
      rw [show rectLink0 (L := singlePlaqBox) (R := 1) (by decide) 0 0 0 0 = ⟨0, ⟨fun _ => 0, hμ⟩⟩ from link4D_eq rfl fun ρ => by fin_cases ρ <;> rfl,
        show rectLink3 (L := singlePlaqBox) (T := 1) (by decide) 0 0 ⟨1, by decide⟩ 0 = ⟨3, ⟨stepSite (fun _ => 0) 0 hμ, by simpa [stepSite] using hν⟩⟩ from
          link4D_eq rfl fun ρ => by fin_cases ρ <;> exact Fin.ext (by simp [rectLink3, site03, stepSite]),
        show rectLink0 (L := singlePlaqBox) (R := 1) (by decide) 0 0 0 ⟨1, by decide⟩ = ⟨0, ⟨stepSite (fun _ => 0) 3 hν, by simpa [stepSite] using hμ⟩⟩ from
          link4D_eq rfl fun ρ => by fin_cases ρ <;> exact Fin.ext (by simp [rectLink0, site03, stepSite]),
        show rectLink3 (L := singlePlaqBox) (T := 1) (by decide) 0 0 0 0 = ⟨3, ⟨fun _ => 0, hν⟩⟩ from link4D_eq rfl fun ρ => by fin_cases ρ <;> rfl]
    exact hS (by decide) (by decide) (by decide)
  have hZ : partitionFn4D singlePlaqBox β = plaqCharCoeff 0 β := by
    unfold partitionFn4D; simp_rw [hBoltz]; rw [integral_plaqHol_singlePlaq (linkWeight β) (continuous_linkWeight β), plaqCharCoeff_zero, linkPartition]
  have hNum : ∫ U, wilsonLoop4D (L := singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U * boltzmann4D β U ∂(μConfig4D singlePlaqBox) = plaqCharCoeff 0 β * charRatio 1 β := by
    simp_rw [show ∀ U : Config4D singlePlaqBox, wilsonLoop4D (L := singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U * boltzmann4D β U =
      (su2CharOnGroup 1 (plaqHol4D U singlePlaq0) / 2) * linkWeight β (plaqHol4D U singlePlaq0) from fun U => by rw [wilsonLoop4D, hLoop U, hBoltz U, su2CharOnGroup_one]]
    rw [integral_plaqHol_singlePlaq (fun g => (su2CharOnGroup 1 g / 2) * linkWeight β g) (((continuous_su2CharOnGroup 1).div_const 2).mul (continuous_linkWeight β)), ← wilsonLoop_1x1_fund β, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have hc0 := (plaqCharCoeff_zero_pos β).ne'; dsimp only; unfold plaqWeight; rw [su2CharOnGroup_one]; field_simp [hc0]
  rw [wilsonExpect4D, hZ, hNum, mul_div_cancel_left₀ _ (plaqCharCoeff_zero_pos β).ne']

theorem wilsonExpect4D_singlePlaq_pos {β : ℝ} (hβ : 0 < β) : 0 < wilsonExpect4D singlePlaqBox 1 1 (by decide) (by decide) 0 0 β := by
  rw [wilsonExpect4D_singlePlaq_eq_charRatio]; exact charRatio_pos 1 hβ

/-- **Master Summary Theorem for Coupled 4D Non-Abelian `SU(2)` Lattice Gauge Theory.** -/
theorem lattice_su2_d4_coupled_area_law_master :
    (∀ (L : Fin 4 → ℕ) (β : ℝ), 0 < partitionFn4D L β ∧ (partitionFn4D L β : ℂ) = ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D L) *
      polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L)) ∧
    (∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (g : GaugeTransform4D L) (U : Config4D L) (β : ℝ),
      wilsonLoop4D hR hT y₀ z₀ (gaugeAct4D g U) = wilsonLoop4D hR hT y₀ z₀ U ∧ boltzmann4D β (gaugeAct4D g U) = boltzmann4D β U) ∧
    (∃ β₀ : ℝ, InStrongCouplingWindow β₀ ∧ 0 < su2CoupledStringTension β₀ ∧ 0 < wilsonExpect4D singlePlaqBox 1 1 (by decide) (by decide) 0 0 β₀) ∧
    (∀ {β : ℝ}, InStrongCouplingWindow β → 0 < su2CoupledStringTension β ∧
      (∀ L : Fin 4 → ℕ, KoteckyPreissCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (PolymerBox4D L)) ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        |wilsonExpect4D L R T hR hT y₀ z₀ β| ≤ Real.exp (-su2CoupledStringTension β * ((R * T : ℕ) : ℝ)))) ∧
    (∀ β : ℝ, wilsonExpect4D singlePlaqBox 1 1 (by decide) (by decide) 0 0 β = charRatio 1 β) := by
  refine ⟨fun L β => ⟨partitionFn4D_pos L β, partitionFn4D_eq_polymerZ L β⟩,
    fun L R T hR hT y₀ z₀ g U β => ⟨wilsonLoop4D_gauge_invariant hR hT y₀ z₀ g U, boltzmann4D_gauge_invariant g U β⟩, ?_,
    fun {_β} hW => ⟨su2CoupledStringTension_pos hW, fun L => koteckyPreissCond_su2_4d L hW.1.le (kp_small_of_window hW),
      fun L R T hR1 hT1 hR hT y₀ z₀ => wilsonExpect4D_area_law_uniform hW L R T hR1 hT1 hR hT y₀ z₀⟩, wilsonExpect4D_singlePlaq_eq_charRatio⟩
  obtain ⟨β₀, hW₀, hσ₀⟩ := strongCouplingWindow_nonempty
  exact ⟨β₀, hW₀, hσ₀, wilsonExpect4D_singlePlaq_pos hW₀.1⟩

end BenchmarkAndMaster
end
end EverythingIsALie.LatticeGauge.SU2D4Coupled
