/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalPlanarity

/-!
# Euler's Formula for Connected Planar Straight-Line Graphs

Proves Euler's formula `|V| - |E| + |F| = 2` for every finite connected
`StraightLineGraph V E` with `Nonempty E` by strong induction on `|E|`, using
the universal edge-deletion rotation-splicing identity `deleteEdge_φ_identity`
and the non-bridge face-separation theorem `face_ne_of_nonBridge`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### Permutation Orbit Helpers for Disjoint Unions -/

/-- Orbits of a disjoint-union permutation split as the sum of the component orbits. -/
private lemma card_permOrbit_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) :
    Nat.card (PermOrbit (Equiv.Perm.sumCongr π₁ π₂)) =
      Nat.card (PermOrbit π₁) + Nat.card (PermOrbit π₂) := by
  let π := Equiv.Perm.sumCongr π₁ π₂
  have hpowL : ∀ n : ℕ, ∀ x : α, (π ^ n) (Sum.inl x) = Sum.inl ((π₁ ^ n) x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; change (π ^ n) (π (Sum.inl x)) = _; exact ih (π₁ x)
  have hpowR : ∀ n : ℕ, ∀ y : β, (π ^ n) (Sum.inr y) = Sum.inr ((π₂ ^ n) y) := by
    intro n; induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; change (π ^ n) (π (Sum.inr y)) = _; exact ih (π₂ y)
  have hL : ∀ x₁ x₂, permReach π (Sum.inl x₁) (Sum.inl x₂) ↔ permReach π₁ x₁ x₂ := by
    intro x₁ x₂; constructor
    · rintro ⟨n, hn⟩; rw [hpowL] at hn; exact ⟨n, Sum.inl.inj hn⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, hpowL n x₁⟩
  have hR : ∀ y₁ y₂, permReach π (Sum.inr y₁) (Sum.inr y₂) ↔ permReach π₂ y₁ y₂ := by
    intro y₁ y₂; constructor
    · rintro ⟨n, hn⟩; rw [hpowR] at hn; exact ⟨n, Sum.inr.inj hn⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, hpowR n y₁⟩
  have hLR : ∀ x y, ¬ permReach π (Sum.inl x) (Sum.inr y) := by
    rintro x y ⟨n, hn⟩; rw [hpowL] at hn; cases hn
  have hRL : ∀ y x, ¬ permReach π (Sum.inr y) (Sum.inl x) := by
    rintro y x ⟨n, hn⟩; rw [hpowR] at hn; cases hn
  let fL : PermOrbit π₁ → PermOrbit π :=
    Quotient.lift (fun x => permOrbitMk π (Sum.inl x))
      (fun x₁ x₂ h => Quotient.sound ((hL x₁ x₂).mpr h))
  let fR : PermOrbit π₂ → PermOrbit π :=
    Quotient.lift (fun y => permOrbitMk π (Sum.inr y))
      (fun y₁ y₂ h => Quotient.sound ((hR y₁ y₂).mpr h))
  have hbij : Function.Bijective (Sum.elim fL fR) := by
    constructor
    · intro u v huv
      rcases u with q₁ | q₁ <;> rcases v with q₂ | q₂
      · refine Quotient.inductionOn₂ q₁ q₂ (fun x₁ x₂ h => ?_) huv
        exact congrArg Sum.inl (Quotient.sound ((hL x₁ x₂).mp (Quotient.exact h)))
      · refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) huv
        exact (hLR x y (Quotient.exact h)).elim
      · refine Quotient.inductionOn₂ q₁ q₂ (fun y x h => ?_) huv
        exact (hRL y x (Quotient.exact h)).elim
      · refine Quotient.inductionOn₂ q₁ q₂ (fun y₁ y₂ h => ?_) huv
        exact congrArg Sum.inr (Quotient.sound ((hR y₁ y₂).mp (Quotient.exact h)))
    · intro q
      refine Quotient.inductionOn q (fun z => ?_)
      rcases z with x | y
      · exact ⟨Sum.inl (permOrbitMk π₁ x), rfl⟩
      · exact ⟨Sum.inr (permOrbitMk π₂ y), rfl⟩
  have heq := Nat.card_congr (Equiv.ofBijective _ hbij).symm
  let : Fintype (PermOrbit π₁) := Fintype.ofFinite _
  let : Fintype (PermOrbit π₂) := Fintype.ofFinite _
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_sum,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]

/-! ### Edge-Deleted Reachability and Bridge Decomposition -/

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-- Undirected adjacency with edge `e₀` deleted. -/
private def adjDel (e₀ : E) (u v : V) : Prop :=
  ∃ e : E, e ≠ e₀ ∧ ((G.src e = u ∧ G.tgt e = v) ∨ (G.tgt e = u ∧ G.src e = v))

private lemma adjDel_symm (e₀ : E) {u v : V} (h : G.adjDel e₀ u v) : G.adjDel e₀ v u := by
  rcases h with ⟨e, hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, hne, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, hne, Or.inl ⟨h2, h1⟩⟩

private lemma reachDel_symm (e₀ : E) {u v : V}
    (h : Relation.ReflTransGen (G.adjDel e₀) u v) :
    Relation.ReflTransGen (G.adjDel e₀) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (G.adjDel_symm e₀ hstep) ih

/-- If two distinct darts share the same base vertex `v`, then `G.σ` has no fixed point there. -/
private lemma σ_ne_self_of_other_dart {d₁ d₂ : E × Bool}
    (hv : G.dartVertex d₁ = G.dartVertex d₂) (hne : d₁ ≠ d₂) : G.σ d₂ ≠ d₂ := by
  let v := G.dartVertex d₂
  have hm1 : d₁ ∈ G.fiberList v := (G.mem_fiberList_iff v d₁).mpr hv
  have hm2 : d₂ ∈ G.fiberList v := (G.mem_fiberList_iff v d₂).mpr rfl
  have hlt : 1 < (G.fiberList v).length := by
    by_contra hle
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hm1
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm2
    have hij : i = j := by omega
    exact hne (hi_eq.symm.trans ((by congr 1 : (G.fiberList v)[i]'hi = (G.fiberList v)[j]'hj).trans hj_eq))
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm2
  change cycleOfListInv (G.fiberList v) d₂ ≠ d₂
  rw [← hj_eq, cycleOfListInv_getElem (G.fiberList_nodup v) j hj]
  intro heq
  have hinj := (List.nodup_iff_injective_getElem.mp (G.fiberList_nodup v))
    (a₁ := ⟨(j + (G.fiberList v).length - 1) % (G.fiberList v).length, Nat.mod_lt _ (by omega)⟩)
    (a₂ := ⟨j, hj⟩) heq
  have hval : (j + (G.fiberList v).length - 1) % (G.fiberList v).length = j :=
    congrArg Fin.val hinj
  by_cases hj0 : j = 0
  · subst hj0
    rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [show j + (G.fiberList v).length - 1 = (j - 1) + (G.fiberList v).length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- If vertex `v` is adjacent to some vertex in `G \ {e₀}`, then no dart of `e₀` at `v`
is fixed by `G.σ`. -/
private lemma σ_ne_self_of_adjDel {e₀ : E} {d : E × Bool} {w : V}
    (hd : d.1 = e₀) (hadj : G.adjDel e₀ (G.dartVertex d) w) : G.σ d ≠ d := by
  rcases hadj with ⟨e, hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · exact G.σ_ne_self_of_other_dart (d₁ := (e, true)) h1 (fun h => hne (hd ▸ congrArg Prod.fst h))
  · exact G.σ_ne_self_of_other_dart (d₁ := (e, false)) h1 (fun h => hne (hd ▸ congrArg Prod.fst h))

/-- In a connected graph, deleting any edge `e₀` partitions `V` into vertices reachable
from `src e₀` or `tgt e₀` in `G \ {e₀}`. -/
private lemma reachDel_src_or_tgt (hconn : G.IsConnected) (e₀ : E) (v : V) :
    Relation.ReflTransGen (G.adjDel e₀) (G.src e₀) v ∨
      Relation.ReflTransGen (G.adjDel e₀) (G.tgt e₀) v := by
  have h := hconn (G.src e₀) v
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, hst⟩
    by_cases he : e = e₀
    · subst he
      rcases hst with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (h2 ▸ Relation.ReflTransGen.refl)
      · exact Or.inl (h2 ▸ Relation.ReflTransGen.refl)
    · have hadj : G.adjDel e₀ _ _ := ⟨e, he, hst⟩
      rcases ih with h1 | h2
      · exact Or.inl (Relation.ReflTransGen.tail h1 hadj)
      · exact Or.inr (Relation.ReflTransGen.tail h2 hadj)

/-- Restricting to a `reachDel`-component yields a connected subgraph. -/
private lemma restrictSubgraph_isConnected_of_reachDel (e₀ : E) (v₀ : V)
    (P : V → Prop) [DecidablePred P] (Q : E → Prop) [DecidablePred Q]
    (hP : ∀ v, P v ↔ Relation.ReflTransGen (G.adjDel e₀) v₀ v)
    (hQ : ∀ e, Q e ↔ e ≠ e₀ ∧ P (G.src e))
    (hsrc : ∀ e, Q e → P (G.src e)) (htgt : ∀ e, Q e → P (G.tgt e)) :
    (G.restrictSubgraph P Q hsrc htgt).IsConnected := by
  let G' := G.restrictSubgraph P Q hsrc htgt
  let adj' : { v : V // P v } → { v : V // P v } → Prop := fun u w =>
    ∃ e : { e : E // Q e }, (G'.src e = u ∧ G'.tgt e = w) ∨ (G'.tgt e = u ∧ G'.src e = w)
  have hto : ∀ u : { v : V // P v },
      Relation.ReflTransGen adj' ⟨v₀, (hP v₀).mpr Relation.ReflTransGen.refl⟩ u := by
    rintro ⟨u, hu⟩
    have hr := (hP u).mp hu
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hrx hxy ih =>
      have hxP : P x := (hP x).mpr hrx
      have hyP : P y := (hP y).mpr (Relation.ReflTransGen.tail hrx hxy)
      refine Relation.ReflTransGen.tail (ih hxP) ?_
      rcases hxy with ⟨e, hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have heQ : Q e := (hQ e).mpr ⟨hne, h1.symm ▸ hxP⟩
        exact ⟨⟨e, heQ⟩, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
      · have heQ : Q e := (hQ e).mpr ⟨hne, h2.symm ▸ hyP⟩
        exact ⟨⟨e, heQ⟩, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
  have hsymm : ∀ {u w : { v : V // P v }},
      Relation.ReflTransGen adj' u w → Relation.ReflTransGen adj' w u := by
    intro u w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Relation.ReflTransGen.head ⟨e, Or.inr ⟨h2, h1⟩⟩ ih
      · exact Relation.ReflTransGen.head ⟨e, Or.inl ⟨h2, h1⟩⟩ ih
  intro u w
  exact (hsymm (hto u)).trans (hto w)

/-- For a bridge `e₀`, the two opposite darts `(e₀, true)` and `(e₀, false)` lie in the
same `G.φ`-orbit. -/
private lemma permReach_bridge (e₀ : E)
    (hbr : ¬ Relation.ReflTransGen (G.adjDel e₀) (G.tgt e₀) (G.src e₀)) :
    permReach G.φ (e₀, true) (e₀, false) := by
  let a : E × Bool := (e₀, true)
  let b : E × Bool := (e₀, false)
  let P₂ : V → Prop := fun v => Relation.ReflTransGen (G.adjDel e₀) (G.tgt e₀) v
  let T₂ : E × Bool → Prop := fun d => d = a ∨ (d.1 ≠ e₀ ∧ P₂ (G.src d.1))
  have hP₂_edge : ∀ e : E, e ≠ e₀ → (P₂ (G.src e) ↔ P₂ (G.tgt e)) := by
    intro e hne; constructor
    · intro h; exact Relation.ReflTransGen.tail h ⟨e, hne, Or.inl ⟨rfl, rfl⟩⟩
    · intro h; exact Relation.ReflTransGen.tail h ⟨e, hne, Or.inr ⟨rfl, rfl⟩⟩
  have hstep : ∀ d : E × Bool, T₂ d → T₂ (G.φ d) ∨ G.φ d = b := by
    intro d hd
    have hv_end : P₂ (G.dartVertex (G.α d)) := by
      rcases hd with rfl | ⟨hne, hps⟩
      · exact Relation.ReflTransGen.refl
      · rcases d with ⟨e, dir⟩; cases dir
        · exact hps
        · exact (hP₂_edge e hne).mp hps
    have hv_φ : P₂ (G.dartVertex (G.φ d)) := by
      have := G.dartVertex_σ (G.α d); exact this.symm ▸ hv_end
    by_cases he : (G.φ d).1 = e₀
    · rcases hφ : G.φ d with ⟨e, dir⟩
      simp only [hφ] at he hv_φ; subst he
      cases dir
      · exact Or.inr rfl
      · exact (hbr hv_φ).elim
    · refine Or.inl (Or.inr ⟨he, ?_⟩)
      rcases hφ : G.φ d with ⟨e, dir⟩
      simp only [hφ] at he hv_φ
      cases dir
      · exact (hP₂_edge e he).mpr hv_φ
      · exact hv_φ
  have hnot_pre : ¬ T₂ (G.φ⁻¹ a) := by
    have hv_pre : G.dartVertex (G.σ⁻¹ a) = G.src e₀ := by
      have h1 := G.dartVertex_σ (G.σ⁻¹ a)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact h1.symm
    have hφa : G.φ⁻¹ a = G.α (G.σ⁻¹ a) := by
      change (G.σ * G.α)⁻¹ a = _; rw [mul_inv_rev]; simp [Equiv.Perm.mul_apply]; rfl
    have hαα : ∀ y : E × Bool, G.α (G.α y) = y := fun ⟨_, dir⟩ => by cases dir <;> rfl
    rw [hφa]
    rintro (heq | ⟨hne, hps⟩)
    · have : G.σ⁻¹ a = b := by
        have := congrArg G.α heq; rwa [hαα] at this
      rw [this] at hv_pre; exact G.src_ne_tgt e₀ hv_pre.symm
    · have hne' : (G.σ⁻¹ a).1 ≠ e₀ := hne
      have hps' : P₂ (G.src (G.σ⁻¹ a).1) := hps
      rcases hs : G.σ⁻¹ a with ⟨e, dir⟩
      simp only [hs] at hv_pre hne' hps'
      cases dir
      · exact hbr (hv_pre ▸ (hP₂_edge e hne').mp hps')
      · exact hbr (hv_pre ▸ hps')
  have hpos : 0 < orderOf G.φ := orderOf_pos G.φ
  have hex : ∃ m : ℕ, ¬ T₂ ((G.φ ^ m) a) := by
    refine ⟨orderOf G.φ - 1, ?_⟩
    have hpow : (G.φ ^ (orderOf G.φ - 1)) a = G.φ⁻¹ a := by
      have h1 : G.φ * G.φ ^ (orderOf G.φ - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
      have h2 : G.φ ((G.φ ^ (orderOf G.φ - 1)) a) = a := by
        change (G.φ * G.φ ^ (orderOf G.φ - 1)) a = a; rw [h1]; rfl
      exact Equiv.Perm.eq_inv_iff_eq.mpr h2
    rwa [hpow]
  classical
  let m := Nat.find hex
  have hm_not : ¬ T₂ ((G.φ ^ m) a) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this] at hm_not
    exact hm_not (Or.inl rfl)
  have hprev : T₂ ((G.φ ^ (m - 1)) a) := by
    by_contra hc; exact Nat.find_min hex (by omega : m - 1 < m) hc
  have hφ_prev : G.φ ((G.φ ^ (m - 1)) a) = (G.φ ^ m) a := by
    change (G.φ * G.φ ^ (m - 1)) a = _; rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  rcases hstep _ hprev with hT | hb
  · exact (hm_not (hφ_prev ▸ hT)).elim
  · exact ⟨m, hφ_prev ▸ hb⟩

/-- **Euler's Formula for Connected Planar Straight-Line Graphs.**
For every finite connected `StraightLineGraph V E` with at least one edge,
`|V| - |E| + |F| = 2`. -/
theorem euler_formula (hconn : G.IsConnected) (hne : Nonempty E) :
    (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (Nat.card G.Face : ℤ) = 2 := by
  suffices hmain : ∀ n : ℕ, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : StraightLineGraph V E), Fintype.card E = n → G.IsConnected → Nonempty E →
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (Nat.card G.Face : ℤ) = 2 from
    hmain (Fintype.card E) G rfl hconn hne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ _ G hcard hconn hne
    classical
    obtain ⟨e₀⟩ := hne
    let a : E × Bool := (e₀, true)
    let b : E × Bool := (e₀, false)
    have hab : a ≠ b := by simp [a, b]
    let φ₁ : Equiv.Perm (E × Bool) := G.φ * Equiv.swap b (G.φ⁻¹ a)
    let φ₂ : Equiv.Perm (E × Bool) := φ₁ * Equiv.swap a (G.φ⁻¹ b)
    obtain ⟨hφ₂a, hφ₂b, hφ₂_sub⟩ := G.deleteEdge_φ_identity e₀
    have hφ₁_step : G.φ⁻¹ b ≠ a → φ₁ (φ₁ (G.φ⁻¹ b)) = a := by
      intro _
      have hne_b : G.φ⁻¹ b ≠ b := by
        intro h
        have h1 : G.φ b = b := Equiv.Perm.eq_inv_iff_eq.mp h.symm
        have h2 := G.dartVertex_σ (G.α b)
        change G.dartVertex (G.φ b) = G.dartVertex a at h2
        rw [h1] at h2; exact G.src_ne_tgt e₀ h2.symm
      have hne_inv : G.φ⁻¹ b ≠ G.φ⁻¹ a := fun h => hab (G.φ⁻¹.injective h).symm
      have hs1 : φ₁ (G.φ⁻¹ b) = b := by
        simp only [φ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_b hne_inv]
        exact G.φ.apply_symm_apply b
      rw [hs1]
      simp only [φ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact G.φ.apply_symm_apply a
    have hreach_φ₁ : G.φ⁻¹ b ≠ a → permReach φ₁ a (G.φ⁻¹ b) := fun hne_a =>
      permReach_symm φ₁ ⟨2, by simpa [sq, Equiv.Perm.mul_apply] using hφ₁_step hne_a⟩
    by_cases hnonbr : Relation.ReflTransGen (G.adjDel e₀) (G.tgt e₀) (G.src e₀)
    · -- **Case 1: Non-bridge edge `e₀`.**
      let Q : E → Prop := fun e => e ≠ e₀
      let G' := G.restrictSubgraph (fun _ => True) Q (fun _ _ => trivial) (fun _ _ => trivial)
      have hG'_conn : G'.IsConnected := by
        have hreach_all : ∀ v : V, Relation.ReflTransGen (G.adjDel e₀) (G.src e₀) v := by
          intro v
          rcases G.reachDel_src_or_tgt hconn e₀ v with h1 | h2
          · exact h1
          · exact (G.reachDel_symm e₀ hnonbr).trans h2
        exact G.restrictSubgraph_isConnected_of_reachDel e₀ (G.src e₀) (fun _ => True) Q
          (fun v => ⟨fun _ => hreach_all v, fun _ => trivial⟩)
          (fun e => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) _ _
      obtain ⟨w, hw_adj, _⟩ : ∃ w, G.adjDel e₀ (G.tgt e₀) w ∧
          Relation.ReflTransGen (G.adjDel e₀) w (G.src e₀) := by
        rcases Relation.ReflTransGen.cases_head hnonbr with heq | ⟨w, h1, h2⟩
        · exact (G.src_ne_tgt e₀ heq.symm).elim
        · exact ⟨w, h1, h2⟩
      have hQ_nonempty : Nonempty { e : E // Q e } := by
        rcases hw_adj with ⟨e, hne, _⟩; exact ⟨⟨e, hne⟩⟩
      have hne_a : G.φ⁻¹ b ≠ a := fun h =>
        G.σ_ne_self_of_adjDel (d := b) rfl hw_adj (show G.φ a = b from Equiv.Perm.eq_inv_iff_eq.mp h.symm)
      have hnot_ab : ¬ permReach G.φ a b := fun hr =>
        G.face_ne_of_nonBridge e₀ hnonbr (Quotient.sound hr)
      have hnot_b_pre : ¬ permReach G.φ b (G.φ⁻¹ a) := fun hr =>
        hnot_ab (permReach_symm G.φ (permReach_trans G.φ hr ⟨1, by simp⟩))
      have hstep1 : Nat.card (PermOrbit φ₁) + 1 = Nat.card (PermOrbit G.φ) :=
        card_permOrbit_mul_swap_of_not_reach G.φ hnot_b_pre
      have hstep2 : Nat.card (PermOrbit φ₂) = Nat.card (PermOrbit φ₁) + 1 :=
        card_permOrbit_mul_swap_of_reach φ₁ hne_a.symm (hreach_φ₁ hne_a)
      let eD : ({ e : E // Q e } × Bool) ≃ { d : E × Bool // d ≠ a ∧ d ≠ b } :=
        { toFun := fun d => ⟨(d.1.1, d.2), fun h => d.1.2 (congrArg Prod.fst h),
            fun h => d.1.2 (congrArg Prod.fst h)⟩
          invFun := fun d => (⟨d.1.1, fun h => by
            rcases d with ⟨⟨e, dir⟩, hda, hdb⟩; dsimp only at h; subst h
            cases dir <;> [exact hdb rfl; exact hda rfl]⟩, d.1.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
      have horb_rest : Nat.card (PermOrbit φ₂) = Nat.card (PermOrbit G'.φ) + 1 :=
        card_permOrbit_restrict_twoCycle φ₂ hab hφ₂a hφ₂b eD G'.φ (fun d =>
          hφ₂_sub (fun _ => True) Q (fun _ _ => trivial) (fun _ _ => trivial) (fun _ h => h)
            (fun _ h => ⟨⟨fun _ => h, fun _ => trivial⟩, ⟨fun _ => h, fun _ => trivial⟩⟩) d)
      have hcardE' : Fintype.card { e : E // Q e } + 1 = Fintype.card E := by
        have heq : E ≃ { e : E // Q e } ⊕ Unit :=
          { toFun := fun e => if h : e = e₀ then Sum.inr () else Sum.inl ⟨e, h⟩
            invFun := Sum.elim Subtype.val (fun _ => e₀)
            left_inv := fun e => by dsimp only; split_ifs <;> simp [*]
            right_inv := fun s => by
              rcases s with ⟨e, hne⟩ | ⟨⟩
              · change (if h : e = e₀ then _ else _) = _; rw [dif_neg hne]; rfl
              · simp }
        simpa [Fintype.card_sum] using (Fintype.card_congr heq).symm
      have hcardV' : Fintype.card { v : V // True } = Fintype.card V := Fintype.card_subtype_true
      have hlt_n : Fintype.card { e : E // Q e } < n := by omega
      have hIH := ih (Fintype.card { e : E // Q e }) hlt_n G' rfl hG'_conn hQ_nonempty
      change (Fintype.card { v : V // True } : ℤ) - (Fintype.card { e : E // Q e } : ℤ) +
        (Nat.card (PermOrbit G'.φ) : ℤ) = 2 at hIH
      change (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (Nat.card (PermOrbit G.φ) : ℤ) = 2
      omega
    · -- **Case 2: Bridge edge `e₀`.**
      let P₁ : V → Prop := fun v => Relation.ReflTransGen (G.adjDel e₀) (G.src e₀) v
      let P₂ : V → Prop := fun v => Relation.ReflTransGen (G.adjDel e₀) (G.tgt e₀) v
      let Q₁ : E → Prop := fun e => e ≠ e₀ ∧ P₁ (G.src e)
      let Q₂ : E → Prop := fun e => e ≠ e₀ ∧ P₂ (G.src e)
      have hP_disj : ∀ v, ¬ (P₁ v ∧ P₂ v) := fun v ⟨h1, h2⟩ =>
        hnonbr (h2.trans (G.reachDel_symm e₀ h1))
      have hP_cov : ∀ v, P₁ v ∨ P₂ v := G.reachDel_src_or_tgt hconn e₀
      have hP₁_e : ∀ e : E, e ≠ e₀ → (P₁ (G.src e) ↔ P₁ (G.tgt e)) := fun e hne =>
        ⟨fun h => Relation.ReflTransGen.tail h ⟨e, hne, Or.inl ⟨rfl, rfl⟩⟩,
         fun h => Relation.ReflTransGen.tail h ⟨e, hne, Or.inr ⟨rfl, rfl⟩⟩⟩
      have hP₂_e : ∀ e : E, e ≠ e₀ → (P₂ (G.src e) ↔ P₂ (G.tgt e)) := fun e hne =>
        ⟨fun h => Relation.ReflTransGen.tail h ⟨e, hne, Or.inl ⟨rfl, rfl⟩⟩,
         fun h => Relation.ReflTransGen.tail h ⟨e, hne, Or.inr ⟨rfl, rfl⟩⟩⟩
      let G₁ := G.restrictSubgraph P₁ Q₁ (fun _ h => h.2) (fun e h => (hP₁_e e h.1).mp h.2)
      let G₂ := G.restrictSubgraph P₂ Q₂ (fun _ h => h.2) (fun e h => (hP₂_e e h.1).mp h.2)
      have hG₁_conn : G₁.IsConnected :=
        G.restrictSubgraph_isConnected_of_reachDel e₀ (G.src e₀) P₁ Q₁
          (fun _ => Iff.rfl) (fun _ => Iff.rfl) _ _
      have hG₂_conn : G₂.IsConnected :=
        G.restrictSubgraph_isConnected_of_reachDel e₀ (G.tgt e₀) P₂ Q₂
          (fun _ => Iff.rfl) (fun _ => Iff.rfl) _ _
      have hcardV : Fintype.card V = Fintype.card { v // P₁ v } + Fintype.card { v // P₂ v } := by
        have heq : V ≃ { v // P₁ v } ⊕ { v // P₂ v } :=
          { toFun := fun v => if h : P₁ v then Sum.inl ⟨v, h⟩
              else Sum.inr ⟨v, (hP_cov v).resolve_left h⟩
            invFun := Sum.elim Subtype.val Subtype.val
            left_inv := fun v => by dsimp only; split_ifs <;> rfl
            right_inv := fun s => by
              rcases s with ⟨v, h1⟩ | ⟨v, h2⟩
              · simp [h1]
              · have hnot : ¬ P₁ v := fun h1 => hP_disj v ⟨h1, h2⟩
                simp [hnot] }
        simpa [Fintype.card_sum] using Fintype.card_congr heq
      have hcardE : Fintype.card E =
          Fintype.card { e // Q₁ e } + Fintype.card { e // Q₂ e } + 1 := by
        have heq : E ≃ ({ e // Q₁ e } ⊕ { e // Q₂ e }) ⊕ Unit :=
          { toFun := fun e => if h : e = e₀ then Sum.inr ()
              else if h1 : P₁ (G.src e) then Sum.inl (Sum.inl ⟨e, h, h1⟩)
              else Sum.inl (Sum.inr ⟨e, h, (hP_cov (G.src e)).resolve_left h1⟩)
            invFun := Sum.elim (Sum.elim Subtype.val Subtype.val) (fun _ => e₀)
            left_inv := fun e => by dsimp only; split_ifs <;> simp [*]
            right_inv := fun s => by
              rcases s with (⟨e, hne, h1⟩ | ⟨e, hne, h2⟩) | ⟨⟩
              · simp [hne, h1]
              · have hnot : ¬ P₁ (G.src e) := fun h1 => hP_disj _ ⟨h1, h2⟩
                simp [hne, hnot]
              · simp }
        simpa [Fintype.card_sum] using Fintype.card_congr heq
      let eSum : ({ e // Q₁ e } × Bool) ⊕ ({ e // Q₂ e } × Bool) ≃
          { d : E × Bool // d ≠ a ∧ d ≠ b } :=
        { toFun := Sum.elim
            (fun d => ⟨(d.1.1, d.2), fun h => d.1.2.1 (congrArg Prod.fst h),
              fun h => d.1.2.1 (congrArg Prod.fst h)⟩)
            (fun d => ⟨(d.1.1, d.2), fun h => d.1.2.1 (congrArg Prod.fst h),
              fun h => d.1.2.1 (congrArg Prod.fst h)⟩)
          invFun := fun d =>
            have hne : d.1.1 ≠ e₀ := fun h => by
              rcases d with ⟨⟨e, dir⟩, hda, hdb⟩; dsimp only at h; subst h
              cases dir <;> [exact hdb rfl; exact hda rfl]
            if h1 : P₁ (G.src d.1.1) then Sum.inl (⟨d.1.1, hne, h1⟩, d.1.2)
            else Sum.inr (⟨d.1.1, hne, (hP_cov _).resolve_left h1⟩, d.1.2)
          left_inv := fun s => by
            rcases s with ⟨⟨e, hne, h1⟩, dir⟩ | ⟨⟨e, hne, h2⟩, dir⟩
            · simp [h1]
            · have hnot : ¬ P₁ (G.src e) := fun h1 => hP_disj _ ⟨h1, h2⟩
              simp [hnot]
          right_inv := fun d => by
            rcases d with ⟨⟨e, dir⟩, hda, hdb⟩; dsimp only; split_ifs <;> rfl }
      have horb_rest : Nat.card (PermOrbit φ₂) =
          Nat.card (PermOrbit G₁.φ) + Nat.card (PermOrbit G₂.φ) + 1 := by
        rw [← card_permOrbit_sumCongr G₁.φ G₂.φ]
        exact card_permOrbit_restrict_twoCycle φ₂ hab hφ₂a hφ₂b eSum
          (Equiv.Perm.sumCongr G₁.φ G₂.φ) (fun s => by
            rcases s with d | d
            · exact hφ₂_sub P₁ Q₁ _ _ (fun _ h => h.1)
                (fun e hne => ⟨⟨fun h => ⟨hne, h⟩, fun h => h.2⟩,
                  ⟨fun h => ⟨hne, (hP₁_e e hne).mpr h⟩, fun h => (hP₁_e e hne).mp h.2⟩⟩) d
            · exact hφ₂_sub P₂ Q₂ _ _ (fun _ h => h.1)
                (fun e hne => ⟨⟨fun h => ⟨hne, h⟩, fun h => h.2⟩,
                  ⟨fun h => ⟨hne, (hP₂_e e hne).mpr h⟩, fun h => (hP₂_e e hne).mp h.2⟩⟩) d)
      have hcomp_empty : ∀ (P : V → Prop) [DecidablePred P] (Q : E → Prop) [DecidablePred Q]
          (v₀ : V) (hP0 : ∀ v, P v ↔ Relation.ReflTransGen (G.adjDel e₀) v₀ v)
          (hQ0 : ∀ e, Q e ↔ e ≠ e₀ ∧ P (G.src e))
          (hsrc : ∀ e, Q e → P (G.src e)) (htgt : ∀ e, Q e → P (G.tgt e)),
          IsEmpty { e // Q e } →
          Fintype.card { v // P v } = 1 ∧ Fintype.card { e // Q e } = 0 ∧
            Nat.card (PermOrbit (G.restrictSubgraph P Q hsrc htgt).φ) = 0 := by
        intro P _ Q _ v₀ hP0 hQ0 hsrc htgt hemp
        have hv_uniq : ∀ v : { v // P v }, v = ⟨v₀, (hP0 v₀).mpr Relation.ReflTransGen.refl⟩ := by
          rintro ⟨v, hv⟩; apply Subtype.ext
          cases (hP0 v).mp hv with
          | refl => rfl
          | tail hrx hxy =>
            rcases hxy with ⟨e, hne, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · exact (hemp.false ⟨e, (hQ0 e).mpr ⟨hne, h1.symm ▸ (hP0 _).mpr hrx⟩⟩).elim
            · exact (hemp.false ⟨e, (hQ0 e).mpr ⟨hne, h2.symm ▸ hv⟩⟩).elim
        let : Unique { v // P v } := ⟨⟨⟨v₀, (hP0 v₀).mpr Relation.ReflTransGen.refl⟩⟩, hv_uniq⟩
        have hE_emp : IsEmpty ({ e // Q e } × Bool) := ⟨fun d => hemp.false d.1⟩
        have hF_emp : IsEmpty (PermOrbit (G.restrictSubgraph P Q hsrc htgt).φ) :=
          ⟨fun q => Quotient.inductionOn q (fun d => hemp.false d.1)⟩
        exact ⟨Fintype.card_unique, Fintype.card_eq_zero,
          Nat.card_eq_zero.mpr (Or.inl hF_emp)⟩
      have hφa_eq_b : G.φ⁻¹ a = b ↔ IsEmpty { e // Q₁ e } := by
        constructor
        · intro heq
          refine ⟨fun ⟨e, hne, h1⟩ => ?_⟩
          have hσa : G.σ a = a := show G.φ b = a from Equiv.Perm.eq_inv_iff_eq.mp heq.symm
          rcases Relation.ReflTransGen.cases_head h1 with hs | ⟨w, hadj, _⟩
          · exact G.σ_ne_self_of_adjDel (d := a) rfl ⟨e, hne, Or.inl ⟨hs.symm, rfl⟩⟩ hσa
          · exact G.σ_ne_self_of_adjDel (d := a) rfl hadj hσa
        · intro hemp
          have hσa : G.σ a = a := by
            by_cases he : (G.σ a).1 = e₀
            · have hv := G.dartVertex_σ a
              rcases hs : G.σ a with ⟨e, dir⟩
              simp only [hs] at he hv; rw [he] at hv ⊢
              cases dir
              · exact (G.src_ne_tgt e₀ hv.symm).elim
              · rfl
            · have hv := G.dartVertex_σ a
              rcases hs : G.σ a with ⟨e, dir⟩
              simp only [hs] at he hv
              cases dir
              · simp only [dartVertex, a, Bool.false_eq_true, ↓reduceIte] at hv
                exact (hemp.false ⟨e, he, (hP₁_e e he).mpr (hv ▸ Relation.ReflTransGen.refl)⟩).elim
              · simp only [dartVertex, a, ↓reduceIte] at hv
                exact (hemp.false ⟨e, he, hv ▸ Relation.ReflTransGen.refl⟩).elim
          exact (Equiv.Perm.eq_inv_iff_eq.mpr (show G.φ b = a from hσa)).symm
      have hφb_eq_a : G.φ⁻¹ b = a ↔ IsEmpty { e // Q₂ e } := by
        constructor
        · intro heq
          refine ⟨fun ⟨e, hne, h2⟩ => ?_⟩
          have hσb : G.σ b = b := show G.φ a = b from Equiv.Perm.eq_inv_iff_eq.mp heq.symm
          rcases Relation.ReflTransGen.cases_head h2 with hs | ⟨w, hadj, _⟩
          · exact G.σ_ne_self_of_adjDel (d := b) rfl ⟨e, hne, Or.inl ⟨hs.symm, rfl⟩⟩ hσb
          · exact G.σ_ne_self_of_adjDel (d := b) rfl hadj hσb
        · intro hemp
          have hσb : G.σ b = b := by
            by_cases he : (G.σ b).1 = e₀
            · have hv := G.dartVertex_σ b
              rcases hs : G.σ b with ⟨e, dir⟩
              simp only [hs] at he hv; rw [he] at hv ⊢
              cases dir
              · rfl
              · exact (G.src_ne_tgt e₀ hv).elim
            · have hv := G.dartVertex_σ b
              rcases hs : G.σ b with ⟨e, dir⟩
              simp only [hs] at he hv
              cases dir
              · simp only [dartVertex, b, Bool.false_eq_true, ↓reduceIte] at hv
                exact (hemp.false ⟨e, he, (hP₂_e e he).mpr (hv ▸ Relation.ReflTransGen.refl)⟩).elim
              · simp only [dartVertex, b, ↓reduceIte] at hv
                exact (hemp.false ⟨e, he, hv ▸ Relation.ReflTransGen.refl⟩).elim
          exact (Equiv.Perm.eq_inv_iff_eq.mpr (show G.φ a = b from hσb)).symm
      have hbr_reach : permReach G.φ b (G.φ⁻¹ a) :=
        permReach_trans G.φ (permReach_symm G.φ (G.permReach_bridge e₀ hnonbr))
          (permReach_symm G.φ ⟨1, by change G.φ (G.φ⁻¹ a) = a; exact G.φ.apply_symm_apply a⟩)
      have hstep1 : Nat.card (PermOrbit φ₁) =
          Nat.card (PermOrbit G.φ) + (if IsEmpty { e // Q₁ e } then 0 else 1) := by
        split_ifs with h1
        · have heq := hφa_eq_b.mpr h1
          have : φ₁ = G.φ := Equiv.ext fun x => by simp [φ₁, heq]
          rw [this, add_zero]
        · have hne_b : b ≠ G.φ⁻¹ a := fun h => h1 (hφa_eq_b.mp h.symm)
          exact card_permOrbit_mul_swap_of_reach G.φ hne_b hbr_reach
      have hstep2 : Nat.card (PermOrbit φ₂) =
          Nat.card (PermOrbit φ₁) + (if IsEmpty { e // Q₂ e } then 0 else 1) := by
        split_ifs with h2
        · have heq := hφb_eq_a.mpr h2
          have : φ₂ = φ₁ := Equiv.ext fun x => by simp [φ₂, heq]
          rw [this, add_zero]
        · have hne_a : G.φ⁻¹ b ≠ a := fun h => h2 (hφb_eq_a.mp h)
          exact card_permOrbit_mul_swap_of_reach φ₁ hne_a.symm (hreach_φ₁ hne_a)
      have hlt1 : Fintype.card { e // Q₁ e } < n := by omega
      have hlt2 : Fintype.card { e // Q₂ e } < n := by omega
      have hside1 : (Fintype.card { v // P₁ v } : ℤ) - (Fintype.card { e // Q₁ e } : ℤ) +
          (Nat.card (PermOrbit G₁.φ) : ℤ) = if IsEmpty { e // Q₁ e } then 1 else 2 := by
        split_ifs with h1
        · obtain ⟨hv, he, hf⟩ := hcomp_empty P₁ Q₁ (G.src e₀) (fun _ => Iff.rfl)
            (fun _ => Iff.rfl) _ _ h1
          rw [hv, he, hf]; norm_num
        · rw [not_isEmpty_iff] at h1
          exact ih (Fintype.card { e // Q₁ e }) hlt1 G₁ rfl hG₁_conn h1
      have hside2 : (Fintype.card { v // P₂ v } : ℤ) - (Fintype.card { e // Q₂ e } : ℤ) +
          (Nat.card (PermOrbit G₂.φ) : ℤ) = if IsEmpty { e // Q₂ e } then 1 else 2 := by
        split_ifs with h2
        · obtain ⟨hv, he, hf⟩ := hcomp_empty P₂ Q₂ (G.tgt e₀) (fun _ => Iff.rfl)
            (fun _ => Iff.rfl) _ _ h2
          rw [hv, he, hf]; norm_num
        · rw [not_isEmpty_iff] at h2
          exact ih (Fintype.card { e // Q₂ e }) hlt2 G₂ rfl hG₂_conn h2
      change (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (Nat.card (PermOrbit G.φ) : ℤ) = 2
      split_ifs at hstep1 hstep2 hside1 hside2 <;> omega

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
