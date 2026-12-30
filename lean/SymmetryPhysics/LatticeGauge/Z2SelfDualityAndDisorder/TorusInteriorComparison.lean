/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.PlaqPartitionFekete

/-!
# Periodic 4-Torus `T⁴(L)` vs Interior Half-Open Box Partition Comparison (`∀ β ≥ 0`)

Embeds the interior half-open 4D box `halfOpenBoxPlaqs (fun μ => L μ - 1)` injectively into the
periodic 4-torus `T⁴(L)` (`∀ μ, 2 ≤ L μ`) without boundary wraparound, proving for every `β ≥ 0`:

1. `Z4D_bounds_halfOpen`: exact free-BC vs half-open box sandwich via boundary-plaquette counting.
2. `Z_T4_bounds_interior_halfOpen`: exact periodic 4-torus `Z_T4 L β 0` vs interior half-open box
   sandwich `Z_plaq P_int β ≤ Z_T4 L β 0 ≤ exp (β * (|Cell L 2| - |P_int|)) * Z_plaq P_int β`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo

noncomputable section

/-! ### 1. Free-BC Box vs Half-Open Box Boundary-Plaquette Comparison (`∀ β ≥ 0`) -/

lemma boxPlaqs_subset_halfOpen_succ (L : Fin 4 → ℕ) :
    boxPlaqs L ⊆ halfOpenBoxPlaqs (fun μ => L μ + 1) := fun p hp => by
  have h := mem_boxPlaqs_iff.mp hp
  exact mem_halfOpenBoxPlaqs_iff.mpr fun μ => ⟨h.1 μ, by have := h.2.1 μ; omega⟩

theorem Z4D_bounds_halfOpen {β : ℝ} (hβ : 0 ≤ β) (L : Fin 4 → ℕ) :
    Z_plaq (halfOpenBoxPlaqs L) β ≤ Z4D L β ∧
    Z4D L β ≤ Real.exp (β * ((6 * (∏ μ : Fin 4, (L μ + 1)) - 6 * (∏ μ : Fin 4, L μ) : ℕ) : ℝ)) *
      Z_plaq (halfOpenBoxPlaqs L) β := by
  have hSub := halfOpenBoxPlaqs_subset_boxPlaqs L
  rw [← Z_plaq_boxPlaqs_eq_Z4D]
  refine ⟨Z_plaq_mono hβ hSub, ?_⟩
  have hDiff : (boxPlaqs L \ halfOpenBoxPlaqs L).card ≤
      6 * (∏ μ : Fin 4, (L μ + 1)) - 6 * (∏ μ : Fin 4, L μ) := by
    rw [Finset.card_sdiff_of_subset hSub, card_halfOpenBoxPlaqs]
    have hLe : (boxPlaqs L).card ≤ (halfOpenBoxPlaqs (fun μ => L μ + 1)).card :=
      Finset.card_le_card (boxPlaqs_subset_halfOpen_succ L)
    rw [card_halfOpenBoxPlaqs] at hLe
    omega
  refine (Z_plaq_le_exp_mul_sub hβ hSub).trans (mul_le_mul_of_nonneg_right ?_ (Z_plaq_pos hβ _).le)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hDiff) hβ)

/-! ### 2. Periodic 4-Torus `T⁴(L)` vs Interior Half-Open Box Comparison (`∀ β ≥ 0`) -/

/-- Canonical map of a `ℤ⁴` link into `Cell L 1` on `T⁴(L)`. -/
def embLinkToCell (L : Fin 4 → ℕ) (e : LinkZ4) : Cell L 1 :=
  (⟨{e.1}, Finset.card_singleton _⟩, fun μ => (e.2 μ : ZMod (L μ)))

/-- Canonical map of a `ℤ⁴` plaquette into `Cell L 2` on `T⁴(L)`. -/
def embPlaqToCell (L : Fin 4 → ℕ) (p : PlaqZ4) : Cell L 2 :=
  (⟨{p.1.1.1, p.1.1.2}, Finset.card_pair p.1.2.ne⟩, fun μ => (p.2 μ : ZMod (L μ)))

private lemma dirPair_eq_of_pair_eq {d₁ d₂ : DirPair4}
    (h : ({d₁.1.1, d₁.1.2} : Finset (Fin 4)) = {d₂.1.1, d₂.1.2}) : d₁ = d₂ := by
  rcases d₁ with ⟨⟨a₁, b₁⟩, h1⟩; rcases d₂ with ⟨⟨a₂, b₂⟩, h2⟩
  have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin 4)) := h ▸ Finset.mem_insert_self a₁ {b₁}
  have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin 4)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
  · exact absurd h1 (lt_irrefl _)
  · rfl
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · exact absurd h1 (lt_irrefl _)

private lemma zmod_int_inj {n : ℕ} [NeZero n] {x y : ℤ}
    (hx0 : 0 ≤ x) (hxn : x < (n : ℤ)) (hy0 : 0 ≤ y) (hyn : y < (n : ℤ))
    (h : (x : ZMod n) = (y : ZMod n)) : x = y := by
  have hxEq : (x : ZMod n) = ((x.toNat : ℕ) : ZMod n) := by rw [← Int.cast_natCast]; congr 1; omega
  have hyEq : (y : ZMod n) = ((y.toNat : ℕ) : ZMod n) := by rw [← Int.cast_natCast]; congr 1; omega
  rw [hxEq, hyEq] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  omega

/-- On `T⁴(L)`, the cellular coboundary `d₁ a (embPlaqToCell L p)` equals the sum of `a` over the
4 embedded boundary links of `p`. -/
lemma d1_embPlaqToCell (L : Fin 4 → ℕ) (a : C1 L) (p : PlaqZ4) :
    d1 L a (embPlaqToCell L p) = ∑ e ∈ plaqEdgesZ4 p, a (embLinkToCell L e) := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hStep : ∀ (α : Fin 4), (fun ρ : Fin 4 => (stepZ4 v α ρ : ZMod (L ρ))) =
      (fun ρ => (v ρ : ZMod (L ρ))) + stepVec L α := fun α => funext fun ρ => by
    by_cases h : ρ = α
    · subst h; simp [stepZ4, stepVec]
    · simp [stepZ4, stepVec, h, Pi.single_eq_of_ne]
  have h13 : (μ, v) ≠ (μ, stepZ4 v ν) := fun h => (stepZ4_ne_self v ν).symm (congrArg Prod.snd h)
  have h24 : (ν, stepZ4 v μ) ≠ (ν, v) := fun h => stepZ4_ne_self v μ (congrArg Prod.snd h)
  have hD : ∀ {α β : Fin 4} {u w : SiteZ4}, α ≠ β → (α, u) ≠ (β, w) := fun h hEq => h (congrArg Prod.fst hEq)
  have hRHS : (∑ e ∈ plaqEdgesZ4 (⟨(μ, ν), hlt⟩, v), a (embLinkToCell L e)) =
      a (embLinkToCell L (μ, v)) + a (embLinkToCell L (ν, stepZ4 v μ)) +
      a (embLinkToCell L (μ, stepZ4 v ν)) + a (embLinkToCell L (ν, v)) := by
    unfold plaqEdgesZ4
    rw [Finset.sum_insert (by simp [h13, hD hne]),
        Finset.sum_insert (by simp [h24, hD hne.symm]),
        Finset.sum_insert (by simp [hD hne]), Finset.sum_singleton]; ring
  rw [hRHS]
  simp only [d1, coboundary, embPlaqToCell, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_subset (s₁ := {μ, ν}) (Finset.subset_univ _) (fun α _ hα => by simp [hα])]
  rw [Finset.sum_pair hne, dif_pos (Finset.mem_insert_self μ {ν}),
      dif_pos (Finset.mem_insert_of_mem (Finset.mem_singleton_self ν))]
  have hEμ : (⟨({μ, ν} : Finset (Fin 4)).erase μ,
      card_erase_of_mem (Finset.card_pair hne) (Finset.mem_insert_self μ {ν})⟩ : Dir 1) =
      ⟨{ν}, Finset.card_singleton ν⟩ := Subtype.ext (by
    ext α; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨h ▸ hne.symm, Or.inr h⟩⟩)
  have hEν : (⟨({μ, ν} : Finset (Fin 4)).erase ν,
      card_erase_of_mem (Finset.card_pair hne) (Finset.mem_insert_of_mem (Finset.mem_singleton_self ν))⟩ : Dir 1) =
      ⟨{μ}, Finset.card_singleton μ⟩ := Subtype.ext (by
    ext α; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ hne, Or.inl h⟩⟩)
  rw [hEμ, hEν]; simp only [embLinkToCell, hStep]; ring

private lemma embPlaqToCell_injOn_interior (L : Fin 4 → ℕ) (hL : ∀ μ, 2 ≤ L μ) [∀ μ, NeZero (L μ)] :
    Set.InjOn (embPlaqToCell L) (halfOpenBoxPlaqs (fun μ => L μ - 1)) := fun p₁ h1 p₂ h2 hEq => by
  have hDir : p₁.1 = p₂.1 := dirPair_eq_of_pair_eq (congrArg (fun c : Cell L 2 => c.1.1) hEq)
  have hV : p₁.2 = p₂.2 := funext fun μ => by
    have hb1 := mem_halfOpenBoxPlaqs_iff.mp h1 μ
    have hb2 := mem_halfOpenBoxPlaqs_iff.mp h2 μ
    exact zmod_int_inj hb1.1 (by have := hL μ; omega) hb2.1 (by have := hL μ; omega)
      (congrFun (congrArg Prod.snd hEq) μ)
  exact Prod.ext hDir hV

private lemma embLinkToCell_injOn_interior (L : Fin 4 → ℕ) (hL : ∀ μ, 2 ≤ L μ) [∀ μ, NeZero (L μ)] :
    Set.InjOn (embLinkToCell L) ((halfOpenBoxPlaqs (fun μ => L μ - 1)).biUnion plaqEdgesZ4) := fun e₁ h1 e₂ h2 hEq => by
  have hS : ({e₁.1} : Finset (Fin 4)) = {e₂.1} := congrArg (fun c : Cell L 1 => c.1.1) hEq
  have hDir : e₁.1 = e₂.1 := Finset.mem_singleton.mp (hS ▸ Finset.mem_singleton_self e₁.1)
  have hStepB : ∀ (v : SiteZ4) (α μ : Fin 4), 0 ≤ v μ → v μ < ((L μ - 1 : ℕ) : ℤ) →
      0 ≤ stepZ4 v α μ ∧ stepZ4 v α μ < (L μ : ℤ) := fun v α μ h0 hlt => by
    unfold stepZ4; by_cases h : μ = α
    · subst h; simp only [Function.update_self]; have := hL μ; omega
    · simp only [Function.update_of_ne h]; have := hL μ; omega
  have hEdgeB : ∀ e ∈ (halfOpenBoxPlaqs (fun μ => L μ - 1)).biUnion plaqEdgesZ4,
      ∀ μ : Fin 4, 0 ≤ e.2 μ ∧ e.2 μ < (L μ : ℤ) := fun e he μ => by
    rcases Finset.mem_biUnion.mp he with ⟨p, hp, hep⟩
    have hpb := mem_halfOpenBoxPlaqs_iff.mp hp μ; have hLμ := hL μ
    rcases p with ⟨⟨⟨α, γ⟩, hlt⟩, v⟩
    simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at hep
    rcases hep with rfl | rfl | rfl | rfl
    · dsimp only at hpb ⊢; exact ⟨hpb.1, by omega⟩
    · dsimp only at hpb ⊢; exact hStepB v α μ hpb.1 hpb.2
    · dsimp only at hpb ⊢; exact hStepB v γ μ hpb.1 hpb.2
    · dsimp only at hpb ⊢; exact ⟨hpb.1, by omega⟩
  have hV : e₁.2 = e₂.2 := funext fun μ =>
    zmod_int_inj (hEdgeB e₁ h1 μ).1 (hEdgeB e₁ h1 μ).2 (hEdgeB e₂ h2 μ).1 (hEdgeB e₂ h2 μ).2
      (congrFun (congrArg Prod.snd hEq) μ)
  exact Prod.ext hDir hV

/-- Lower bound `Z_plaq (halfOpenBoxPlaqs (L - 1)) β ≤ Z_T4 L β 0` for `∀ μ, 2 ≤ L μ` and `β ≥ 0`. -/
private lemma Z_T4_ge_Z_plaq_interior (L : Fin 4 → ℕ) (hL : ∀ μ, 2 ≤ L μ)
    [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) :
    Z_plaq (halfOpenBoxPlaqs (fun μ => L μ - 1)) β ≤ Z_T4 L β 0 := by
  set P_int := halfOpenBoxPlaqs (fun μ => L μ - 1)
  set E_int := P_int.biUnion plaqEdgesZ4
  have hPInj := embPlaqToCell_injOn_interior L hL
  set Q : Finset (Cell L 2) := P_int.image (embPlaqToCell L)
  have hCardQ : Q.card = P_int.card := Finset.card_image_of_injOn hPInj
  rw [Z_T4_high_temp_expansion]; unfold Z_plaq
  have hCoshLe : (Real.cosh β) ^ P_int.card ≤ (Real.cosh β) ^ Fintype.card (Cell L 2) :=
    pow_le_pow_right₀ (one_le_cosh_all β) (hCardQ ▸ Finset.card_le_univ Q)
  have hS0 : ∀ S : LinearMap.ker (d1T L),
      z2Spin (dot L 2 S.1 0) * (Real.tanh β) ^ hammingWeight S.1 = (Real.tanh β) ^ hammingWeight S.1 := fun S => by
    have : dot L 2 S.1 0 = 0 := by simp [dot]
    rw [this, z2Spin_zero, one_mul]
  simp_rw [hS0]
  let toKer : Finset PlaqZ4 → C2 L := fun S c => if c ∈ S.image (embPlaqToCell L) then 1 else 0
  have hKerMem : ∀ S ∈ closedSurfacesIn P_int, toKer S ∈ LinearMap.ker (d1T L) := fun S hS => by
    rcases mem_closedSurfacesIn_iff.mp hS with ⟨hSP, hCl⟩
    rw [LinearMap.mem_ker]; ext c₀
    let δ₀ : C1 L := Pi.single (M := fun _ => ZMod 2) c₀ (1 : ZMod 2)
    have hDot0 : dot L 1 δ₀ (d1T L (toKer S)) = 0 := by
      rw [← dot_coboundary]; unfold dot
      have hInd : ∀ c : Cell L 2, d1 L δ₀ c * toKer S c =
          if c ∈ S.image (embPlaqToCell L) then d1 L δ₀ c else 0 := fun c => by
        dsimp only [toKer]; split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun c _ => hInd c), ← Finset.sum_filter]
      have hF : (Finset.univ.filter fun c : Cell L 2 => c ∈ S.image (embPlaqToCell L)) =
          S.image (embPlaqToCell L) := by ext c; simp
      rw [hF, Finset.sum_image (hPInj.mono hSP)]
      have h1 : ∀ p ∈ S, d1 L δ₀ (embPlaqToCell L p) =
          ∑ e ∈ E_int, (if e ∈ plaqEdgesZ4 p then (1 : ZMod 2) else 0) * δ₀ (embLinkToCell L e) := fun p hp => by
        rw [d1_embPlaqToCell]; simp_rw [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter (p := (· ∈ plaqEdgesZ4 p))]
        congr 1; ext e
        simp only [Finset.mem_filter]
        exact ⟨fun he => ⟨Finset.mem_biUnion.mpr ⟨p, hSP hp, he⟩, he⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_eq_zero fun e _ => by rw [← Finset.sum_mul, ← boundaryZ4, hCl e, zero_mul]
    have hEval : dot L 1 δ₀ (d1T L (toKer S)) = d1T L (toKer S) c₀ := by
      unfold dot; rw [Finset.sum_eq_single c₀]
      · simp [δ₀]
      · intro c _ hc; simp [δ₀, Pi.single_eq_of_ne hc]
      · intro hm; exact absurd (Finset.mem_univ c₀) hm
    rw [← hEval, hDot0]; rfl
  have hHW : ∀ S ∈ closedSurfacesIn P_int, hammingWeight (toKer S) = S.card := fun S hS => by
    have hSP := (mem_closedSurfacesIn_iff.mp hS).1
    unfold hammingWeight
    have hF : (Finset.univ.filter fun c : Cell L 2 => toKer S c = 1) = S.image (embPlaqToCell L) := by
      ext c; simp only [toKer, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with hc <;> simp [hc]
    rw [hF, Finset.card_image_of_injOn (hPInj.mono hSP)]
  have hToKerInj : Set.InjOn toKer (closedSurfacesIn P_int) := fun S₁ h1 S₂ h2 hEq => by
    have hS1 := (mem_closedSurfacesIn_iff.mp h1).1; have hS2 := (mem_closedSurfacesIn_iff.mp h2).1
    ext p; constructor
    · intro hp
      have h1' : toKer S₂ (embPlaqToCell L p) = 1 := by
        rw [← hEq]; exact if_pos (Finset.mem_image_of_mem _ hp)
      have hmem : embPlaqToCell L p ∈ S₂.image (embPlaqToCell L) := by
        by_contra hnot; dsimp only [toKer] at h1'; rw [if_neg hnot] at h1'; exact zero_ne_one h1'
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hqEq⟩
      exact (hPInj (hS2 hq) (hS1 hp) hqEq) ▸ hq
    · intro hp
      have h2' : toKer S₁ (embPlaqToCell L p) = 1 := by
        rw [hEq]; exact if_pos (Finset.mem_image_of_mem _ hp)
      have hmem : embPlaqToCell L p ∈ S₁.image (embPlaqToCell L) := by
        by_contra hnot; dsimp only [toKer] at h2'; rw [if_neg hnot] at h2'; exact zero_ne_one h2'
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hqEq⟩
      exact (hPInj (hS1 hq) (hS2 hp) hqEq) ▸ hq
  let emb : { S : Finset PlaqZ4 // S ∈ closedSurfacesIn P_int } ↪ LinearMap.ker (d1T L) :=
    ⟨fun S => ⟨toKer S.1, hKerMem S.1 S.2⟩,
     fun S₁ S₂ h => Subtype.ext (hToKerInj S₁.2 S₂.2 (congrArg Subtype.val h))⟩
  have hStep : ∀ (instF : Fintype (LinearMap.ker (d1T L))),
      (∑ S ∈ closedSurfacesIn P_int, (Real.tanh β) ^ S.card) ≤
        @Finset.sum _ _ _ (@Finset.univ _ instF) (fun K => (Real.tanh β) ^ hammingWeight K.1) := fun instF => by
    calc (∑ S ∈ closedSurfacesIn P_int, (Real.tanh β) ^ S.card)
        = ∑ S ∈ (closedSurfacesIn P_int).attach, (Real.tanh β) ^ hammingWeight (emb S).1 := by
            rw [← Finset.sum_attach (closedSurfacesIn P_int)]
            exact Finset.sum_congr rfl fun S _ => by
              change Real.tanh β ^ S.1.card = Real.tanh β ^ hammingWeight (toKer S.1); rw [hHW S.1 S.2]
      _ = ∑ K ∈ (closedSurfacesIn P_int).attach.map emb, (Real.tanh β) ^ hammingWeight K.1 :=
            (Finset.sum_map (closedSurfacesIn P_int).attach emb (fun K => (Real.tanh β) ^ hammingWeight K.1)).symm
      _ ≤ @Finset.sum _ _ _ (@Finset.univ _ instF) (fun K => (Real.tanh β) ^ hammingWeight K.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => @Finset.mem_univ _ instF x)
              fun _ _ _ => pow_nonneg (tanh_nonneg_of_nonneg hβ) _
  exact mul_le_mul hCoshLe (hStep _)
    (Finset.sum_nonneg fun _ _ => pow_nonneg (tanh_nonneg_of_nonneg hβ) _)
    (pow_nonneg (Real.cosh_pos β).le _)

/-- Upper bound `Z_T4 L β 0 ≤ exp (β * (|Cell L 2| - |P_int|)) * Z_plaq P_int β`. -/
private lemma Z_T4_le_exp_mul_Z_plaq_interior (L : Fin 4 → ℕ) (hL : ∀ μ, 2 ≤ L μ)
    [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) :
    let P_int := halfOpenBoxPlaqs (fun μ => L μ - 1)
    Z_T4 L β 0 ≤ Real.exp (β * ((Fintype.card (Cell L 2) - P_int.card : ℕ) : ℝ)) * Z_plaq P_int β := by
  intro P_int
  set E_int := P_int.biUnion plaqEdgesZ4
  have hPInj := embPlaqToCell_injOn_interior L hL
  have hEInj := embLinkToCell_injOn_interior L hL
  set Q : Finset (Cell L 2) := P_int.image (embPlaqToCell L)
  have hCardQ : Q.card = P_int.card := Finset.card_image_of_injOn hPInj
  set E_T4 : Finset (Cell L 1) := E_int.image (embLinkToCell L)
  have hCardE : E_T4.card = E_int.card := Finset.card_image_of_injOn hEInj
  have hStep1 : Z_T4 L β 0 ≤ Real.exp (β * ((Fintype.card (Cell L 2) - P_int.card : ℕ) : ℝ)) *
      ((1 / (2 : ℝ) ^ Fintype.card (Cell L 1)) *
        ∑ a : C1 L, ∏ q ∈ Q, Real.exp (β * z2Spin (d1 L a q))) := by
    unfold Z_T4; rw [mul_left_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ Fintype.card (Cell L 1) by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    have hSplit : (∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p + (0 : C2 L) p))) =
        (∏ p ∈ Finset.univ \ Q, Real.exp (β * z2Spin (d1 L a p))) *
        (∏ p ∈ Q, Real.exp (β * z2Spin (d1 L a p))) := by
      simp_rw [Pi.zero_apply, add_zero]; exact (Finset.prod_sdiff (Finset.subset_univ Q)).symm
    rw [hSplit]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hCardDiff : (Finset.univ \ Q).card = Fintype.card (Cell L 2) - P_int.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, hCardQ]
    calc (∏ p ∈ Finset.univ \ Q, Real.exp (β * z2Spin (d1 L a p)))
        ≤ ∏ _p ∈ Finset.univ \ Q, Real.exp β := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ =>
          Real.exp_le_exp.mpr (by
            rcases z2_cases (d1 L a p) with h | h
            · simp [z2Spin, h]
            · simp [z2Spin, h]; linarith)
      _ = Real.exp (β * ((Fintype.card (Cell L 2) - P_int.card : ℕ) : ℝ)) := by
          rw [Finset.prod_const, hCardDiff, ← Real.exp_nat_mul]; congr 1; ring
  have hAvgEq : (1 / (2 : ℝ) ^ Fintype.card (Cell L 1)) *
      ∑ a : C1 L, ∏ q ∈ Q, Real.exp (β * z2Spin (d1 L a q)) = Z_plaq P_int β := by
    have hEsub : ∀ p ∈ P_int, plaqEdgesZ4 p ⊆ E_int := fun p hp => Finset.subset_biUnion_of_mem plaqEdgesZ4 hp
    rw [Z_plaq_eq_spin_avg hEsub β]
    let eSplit : C1 L ≃ ({ c : Cell L 1 // c ∈ E_T4 } → ZMod 2) × ({ c : Cell L 1 // c ∉ E_T4 } → ZMod 2) :=
      Equiv.piEquivPiSubtypeProd (· ∈ E_T4) (fun _ => ZMod 2)
    let φ : { e : LinkZ4 // e ∈ E_int } ≃ { c : Cell L 1 // c ∈ E_T4 } :=
      { toFun := fun e => ⟨embLinkToCell L e.1, Finset.mem_image_of_mem _ e.2⟩
        invFun := fun c => ⟨Classical.choose (Finset.mem_image.mp c.2),
          (Classical.choose_spec (Finset.mem_image.mp c.2)).1⟩
        left_inv := fun ⟨e, he⟩ => Subtype.ext (hEInj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (embLinkToCell L) he))).1 he
          (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (embLinkToCell L) he))).2)
        right_inv := fun ⟨c, hc⟩ => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp hc)).2 }
    have hTerm : ∀ (u : { c : Cell L 1 // c ∈ E_T4 } → ZMod 2) (v : { c : Cell L 1 // c ∉ E_T4 } → ZMod 2),
        (∏ q ∈ Q, Real.exp (β * z2Spin (d1 L (eSplit.symm (u, v)) q))) =
        ∏ p ∈ P_int, Real.exp (β * z2Spin (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E_int then u (φ ⟨e, he⟩) else 0)) := fun u v => by
      rw [Finset.prod_image hPInj]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [d1_embPlaqToCell]; congr 3; refine Finset.sum_congr rfl fun e he => ?_
      have heE : e ∈ E_int := hEsub p hp he; rw [dif_pos heE]
      change eSplit.symm (u, v) (φ ⟨e, heE⟩).1 = u (φ ⟨e, heE⟩)
      simp [eSplit, Equiv.piEquivPiSubtypeProd, (φ ⟨e, heE⟩).2]
    rw [Fintype.sum_equiv eSplit _ (fun uv => ∏ q ∈ Q, Real.exp (β * z2Spin (d1 L (eSplit.symm uv) q)))
        (fun a => by rw [eSplit.symm_apply_apply]), Fintype.sum_prod_type]
    simp_rw [hTerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hCardComp : Fintype.card ({ c : Cell L 1 // c ∉ E_T4 } → ZMod 2) =
        2 ^ (Fintype.card (Cell L 1) - E_int.card) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe, hCardE]
    have hPowAdd : (2 : ℝ) ^ Fintype.card (Cell L 1) =
        (2 : ℝ) ^ E_int.card * (2 : ℝ) ^ (Fintype.card (Cell L 1) - E_int.card) := by
      rw [← pow_add]; congr 1
      have hle : E_int.card ≤ Fintype.card (Cell L 1) := hCardE ▸ Finset.card_le_univ E_T4
      omega
    have hReidx : (∑ u : { c : Cell L 1 // c ∈ E_T4 } → ZMod 2,
        ∏ p ∈ P_int, Real.exp (β * z2Spin (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E_int then u (φ ⟨e, he⟩) else 0))) =
        ∑ U : { e : LinkZ4 // e ∈ E_int } → ZMod 2,
          ∏ p ∈ P_int, Real.exp (β * z2Spin (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E_int then U ⟨e, he⟩ else 0)) :=
      Fintype.sum_equiv (Equiv.arrowCongr φ.symm (Equiv.refl (ZMod 2))) _ _ fun u =>
        Finset.prod_congr rfl fun p _ => congrArg (fun x => Real.exp (β * z2Spin x))
          (Finset.sum_congr rfl fun e _ => by split_ifs <;> simp [Equiv.arrowCongr])
    rw [hCardComp, hReidx, hPowAdd]
    have hne1 : (2 : ℝ) ^ E_int.card ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (Fintype.card (Cell L 1) - E_int.card) ≠ 0 := by positivity
    push_cast; field_simp [hne1, hne2]
  rwa [hAvgEq] at hStep1

/-- **Periodic 4-Torus `T⁴(L)` vs Interior Half-Open Box Sandwich (`∀ L ≥ 2, ∀ β ≥ 0`).** -/
theorem Z_T4_bounds_interior_halfOpen (L : Fin 4 → ℕ) (hL : ∀ μ, 2 ≤ L μ)
    [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) :
    let P_int := halfOpenBoxPlaqs (fun μ => L μ - 1)
    Z_plaq P_int β ≤ Z_T4 L β 0 ∧
    Z_T4 L β 0 ≤ Real.exp (β * ((Fintype.card (Cell L 2) - P_int.card : ℕ) : ℝ)) * Z_plaq P_int β :=
  ⟨Z_T4_ge_Z_plaq_interior L hL hβ, Z_T4_le_exp_mul_Z_plaq_interior L hL hβ⟩

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
