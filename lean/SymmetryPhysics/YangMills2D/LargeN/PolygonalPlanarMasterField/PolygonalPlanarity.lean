/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalPermOrbits
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalOuterMatrix

/-!
# Edge-Deletion Rotation Splicing for Planar Straight-Line Graphs

Defines `StraightLineGraph.restrictSubgraph` and proves the universal edge-deletion identity
`deleteEdge_φ_identity`: deleting edge `e₀` transforms `G.φ` into
`φ₂ = G.φ * Equiv.swap (e₀, false) (G.φ⁻¹ (e₀, true)) * Equiv.swap (e₀, true) (G.φ⁻¹ (e₀, false))`
with `{(e₀, true), (e₀, false)}` as a disjoint 2-cycle.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 2. Universal Edge-Deletion Rotation Splicing and Euler's Formula -/

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-- Restrict a `StraightLineGraph` to subsets `V' ⊆ V`, `E' ⊆ E` closed under `src`/`tgt`. -/
def restrictSubgraph (P : V → Prop) [DecidablePred P] (Q : E → Prop) [DecidablePred Q]
    (hsrc : ∀ e : E, Q e → P (G.src e)) (htgt : ∀ e : E, Q e → P (G.tgt e)) :
    StraightLineGraph { v : V // P v } { e : E // Q e } where
  pos v := G.pos v.1
  pos_inj _ _ h := Subtype.ext (G.pos_inj h)
  src e := ⟨G.src e.1, hsrc e.1 e.2⟩
  tgt e := ⟨G.tgt e.1, htgt e.1 e.2⟩
  src_ne_tgt e h := G.src_ne_tgt e.1 (congrArg Subtype.val h)
  seg_disjoint_seg hne := G.seg_disjoint_seg (fun h => hne (Subtype.ext h))
  seg_disjoint_vert e v := G.seg_disjoint_vert e.1 v.1

/-- Splicing one element out of a `Nodup` list matches `cycleOfListInv * swap`. -/
private lemma cycleOfListInv_erase {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {L : List α} (hnd : L.Nodup)
    (a : α) (ha : a ∈ L) {x : α} (hx : x ∈ L) (hxa : x ≠ a) :
    cycleOfListInv (L.erase a) x =
      (if cycleOfListInv L x = a then cycleOfListInv L a else cycleOfListInv L x) := by
  have hnd' : (L.erase a).Nodup := hnd.erase a
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  set a₀ := L[i]'hi
  have hlen_gt : 1 < L.length := by
    by_contra hle
    have hlen1 : L.length = 1 := by omega
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have : j = i := by omega
    exact hxa (by subst this; rfl)
  obtain ⟨A, B, hL_eq⟩ : ∃ A B : List α, L = A ++ [a₀] ++ B := by
    refine ⟨L.take i, L.drop (i + 1), ?_⟩
    have h1 := List.take_append_drop i L
    rw [List.drop_eq_getElem_cons hi] at h1
    rw [List.append_assoc, List.singleton_append]
    exact h1.symm
  have ha_notA : a₀ ∉ A := by
    have hnd0 := hL_eq ▸ hnd
    have hnd1 := (List.nodup_append.mp hnd0).1
    exact fun hm => (List.nodup_append.mp hnd1).2.2 a₀ hm a₀ (List.mem_singleton_self a₀) rfl
  have hAB_eq : L.erase a₀ = A ++ B := by
    rw [hL_eq, List.append_assoc, List.erase_append_right _ ha_notA, List.singleton_append,
      List.erase_cons_head]
  have hmem_AB : x ∈ A ++ B := by
    rw [← hAB_eq]; exact (List.mem_erase_of_ne hxa).mpr hx
  set y := cycleOfListInv (L.erase a₀) x
  have hy_mem_er : y ∈ L.erase a₀ := (cycleOfListInv_mem_iff x).mpr ((List.mem_erase_of_ne hxa).mpr hx)
  have hy_mem : y ∈ L := List.mem_of_mem_erase hy_mem_er
  have hy_ne : y ≠ a₀ := fun h => by
    rw [h, hAB_eq] at hy_mem_er
    have hnd0 := hL_eq ▸ hnd
    rcases List.mem_append.mp hy_mem_er with hA | hB
    · exact ha_notA hA
    · exact (List.nodup_append.mp hnd0).2.2 a₀
        (List.mem_append_right A (List.mem_singleton_self a₀)) a₀ hB rfl
  -- It suffices to show `cycleOfList L (if ...)` = `x`!
  have hcy_er : cycleOfList (A ++ B) y = x := by
    dsimp only [y]; rw [← hAB_eq, cycleOfList_cycleOfListInv hnd']
  -- Check `cycleOfList L y`: either `x` (when `y` is not right before `a₀`), or `a₀` (when `y` IS right before `a₀`, in which case `cycleOfList L a₀ = x`)!
  have hstep_L : cycleOfList L y = x ∨ (cycleOfList L y = a₀ ∧ cycleOfList L a₀ = x) := by
    have hAB_nd : (A ++ B).Nodup := hAB_eq ▸ hnd'
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hAB_eq ▸ hy_mem_er)
    rw [← hj_eq, cycleOfList_getElem hAB_nd j hj] at hcy_er
    -- Compute `cycleOfList L` at `y = (A ++ B)[j]`
    have hL_len : L.length = A.length + B.length + 1 := by rw [hL_eq]; simp; omega
    have hAB_len : (A ++ B).length = A.length + B.length := List.length_append
    by_cases hjA : j < A.length
    · have hy_L : L[j]'(by omega) = y := by
        rw [← hj_eq, List.getElem_append_left hjA]; simp [hL_eq, List.getElem_append_left hjA]
      by_cases hj_lastA : j + 1 = A.length
      · right
        have h1 : cycleOfList L y = a₀ := by
          rw [← hy_L, cycleOfList_getElem hnd j (by omega)]
          have hmod : (j + 1) % L.length = A.length := by rw [hj_lastA, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          simp only [hL_eq, List.append_assoc, List.getElem_append_right le_rfl,
            Nat.sub_self, List.singleton_append, List.getElem_cons_zero]
        have h2 : cycleOfList L a₀ = x := by
          have ha_L : L[A.length]'(by omega) = a₀ := by
            simp [hL_eq, List.append_assoc]
          rw [← ha_L, cycleOfList_getElem hnd A.length (by omega), ← hcy_er]
          by_cases hB0 : B.length = 0
          · have hBnil : B = [] := List.length_eq_zero_iff.mp hB0
            have hm1 : (A.length + 1) % L.length = 0 := by
              rw [show A.length + 1 = L.length by omega, Nat.mod_self]
            have hm2 : (j + 1) % (A ++ B).length = 0 := by
              rw [show j + 1 = (A ++ B).length by omega, Nat.mod_self]
            simp only [hm1, hm2]
            simp only [hL_eq, hBnil, List.append_nil, List.getElem_append_left (by omega : 0 < A.length)]
          · have hm1 : (A.length + 1) % L.length = A.length + 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (j + 1) % (A ++ B).length = A.length := by
              rw [hj_lastA, Nat.mod_eq_of_lt (by omega)]
            simp only [hm1, hm2]
            simp only [hL_eq, List.append_assoc, List.getElem_append_right (by omega : A.length ≤ A.length + 1),
              List.getElem_append_right le_rfl, show A.length + 1 - A.length = 1 by omega,
              Nat.sub_self, List.singleton_append, List.getElem_cons_succ]
        exact ⟨h1, h2⟩
      · left
        rw [← hy_L, cycleOfList_getElem hnd j (by omega), ← hcy_er]
        have hm1 : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (j + 1) % (A ++ B).length = j + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm1, hm2]
        simp only [hL_eq, List.append_assoc, List.getElem_append_left (by omega : j + 1 < A.length)]
    · have hy_L : L[j + 1]'(by omega) = y := by
        rw [← hj_eq, List.getElem_append_right (by omega)]
        simp only [hL_eq, List.append_assoc, List.getElem_append_right (by omega : A.length ≤ j + 1),
          show j + 1 - A.length = (j - A.length) + 1 by omega, List.singleton_append, List.getElem_cons_succ]
      by_cases hj_last : j + 1 = (A ++ B).length
      · by_cases hA0 : A.length = 0
        · right
          have hAnil : A = [] := List.length_eq_zero_iff.mp hA0
          have h1 : cycleOfList L y = a₀ := by
            rw [← hy_L, cycleOfList_getElem hnd (j + 1) (by omega)]
            have hm1 : (j + 1 + 1) % L.length = 0 := by
              rw [show j + 1 + 1 = L.length by omega, Nat.mod_self]
            simp only [hm1]
            simp only [hL_eq, hAnil, List.nil_append, List.singleton_append, List.getElem_cons_zero]
          have h2 : cycleOfList L a₀ = x := by
            have ha_L : L[0]'(by omega) = a₀ := by simp [hL_eq, hAnil]
            rw [← ha_L, cycleOfList_getElem hnd 0 (by omega), ← hcy_er]
            have hm1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (j + 1) % (A ++ B).length = 0 := by rw [hj_last, Nat.mod_self]
            simp only [hm1, hm2]
            simp only [hL_eq, hAnil, List.nil_append, List.singleton_append, List.getElem_cons_succ]
          exact ⟨h1, h2⟩
        · left
          rw [← hy_L, cycleOfList_getElem hnd (j + 1) (by omega), ← hcy_er]
          have hm1 : (j + 1 + 1) % L.length = 0 := by
            rw [show j + 1 + 1 = L.length by omega, Nat.mod_self]
          have hm2 : (j + 1) % (A ++ B).length = 0 := by rw [hj_last, Nat.mod_self]
          simp only [hm1, hm2]
          simp only [hL_eq, List.append_assoc, List.getElem_append_left (by omega : 0 < A.length)]
      · left
        rw [← hy_L, cycleOfList_getElem hnd (j + 1) (by omega), ← hcy_er]
        have hm1 : (j + 1 + 1) % L.length = j + 2 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (j + 1) % (A ++ B).length = j + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm1, hm2]
        simp only [hL_eq, List.append_assoc,
          List.getElem_append_right (by omega : A.length ≤ j + 2),
          List.getElem_append_right (by omega : A.length ≤ j + 1),
          show j + 2 - A.length = (j + 1 - A.length) + 1 by omega,
          List.singleton_append, List.getElem_cons_succ]
  rcases hstep_L with h1 | ⟨h1, h2⟩
  · have hinv_x : cycleOfListInv L x = y := by rw [← h1, cycleOfListInv_cycleOfList hnd]
    rw [if_neg (hinv_x ▸ hy_ne), hinv_x]
  · have hinv_x : cycleOfListInv L x = a₀ := by rw [← h2, cycleOfListInv_cycleOfList hnd]
    have hinv_a : cycleOfListInv L a₀ = y := by rw [← h1, cycleOfListInv_cycleOfList hnd]
    rw [if_pos hinv_x, hinv_a]

/-- Deleting edge `e₀` transforms the global face permutation into
`φ₂ = G.φ * Equiv.swap (e₀, false) (G.φ⁻¹ (e₀, true)) * Equiv.swap (e₀, true) (G.φ⁻¹ (e₀, false))`,
which has `{(e₀, true), (e₀, false)}` as a 2-cycle and agrees with the restricted `φ'` on all
remaining darts! -/
lemma deleteEdge_φ_identity (e₀ : E) :
    let a : E × Bool := (e₀, true)
    let b : E × Bool := (e₀, false)
    let φ₂ : Equiv.Perm (E × Bool) := G.φ * Equiv.swap b (G.φ⁻¹ a) * Equiv.swap a (G.φ⁻¹ b)
    φ₂ a = b ∧ φ₂ b = a ∧
      ∀ (P : V → Prop) [DecidablePred P] (Q : E → Prop) [DecidablePred Q]
        (hsrc : ∀ e : E, Q e → P (G.src e)) (htgt : ∀ e : E, Q e → P (G.tgt e)),
        (∀ e : E, Q e → e ≠ e₀) →
        (∀ e : E, e ≠ e₀ → (P (G.src e) ↔ Q e) ∧ (P (G.tgt e) ↔ Q e)) →
        let G' := G.restrictSubgraph P Q hsrc htgt
        ∀ d : { e : E // Q e } × Bool,
          ((G'.φ d).1.1, (G'.φ d).2) = φ₂ (d.1.1, d.2) := by
  intro a b φ₂
  have hab : a ≠ b := by simp [a, b]
  have hσ_disj : G.dartVertex a ≠ G.dartVertex b := G.src_ne_tgt e₀
  have hσ_inv : ∀ y : E × Bool, G.σ (G.σ⁻¹ y) = y := fun y => G.σ.apply_symm_apply y
  have hσa_ne_b : G.σ⁻¹ a ≠ b := fun h => hσ_disj (by
    have := G.dartVertex_σ (G.σ⁻¹ a); rw [hσ_inv, h] at this; exact this)
  have hσb_ne_a : G.σ⁻¹ b ≠ a := fun h => hσ_disj (by
    have := G.dartVertex_σ (G.σ⁻¹ b); rw [hσ_inv, h] at this; exact this.symm)
  let σ₂ : Equiv.Perm (E × Bool) := G.σ * Equiv.swap a (G.σ⁻¹ a) * Equiv.swap b (G.σ⁻¹ b)
  have hφ₂_eq : φ₂ = σ₂ * G.α := by
    refine Equiv.ext fun x => ?_
    have hα_swap : ∀ u v y : E × Bool, G.α (Equiv.swap u v y) = Equiv.swap (G.α u) (G.α v) (G.α y) := by
      intro u v y
      by_cases hyu : y = u
      · subst hyu; simp
      · by_cases hyv : y = v
        · subst hyv; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv,
            Equiv.swap_apply_of_ne_of_ne (fun h => hyu (G.α.injective h)) (fun h => hyv (G.α.injective h))]
    have hφa : G.φ⁻¹ a = G.α (G.σ⁻¹ a) := by
      change (G.σ * G.α)⁻¹ a = _; rw [mul_inv_rev]; simp [Equiv.Perm.mul_apply]; rfl
    have hφb : G.φ⁻¹ b = G.α (G.σ⁻¹ b) := by
      change (G.σ * G.α)⁻¹ b = _; rw [mul_inv_rev]; simp [Equiv.Perm.mul_apply]; rfl
    change G.φ (Equiv.swap b (G.φ⁻¹ a) (Equiv.swap a (G.φ⁻¹ b) x)) =
      G.σ (Equiv.swap a (G.σ⁻¹ a) (Equiv.swap b (G.σ⁻¹ b) (G.α x)))
    rw [hφa, hφb]
    change G.σ (G.α (Equiv.swap (G.α a) (G.α (G.σ⁻¹ a)) (Equiv.swap (G.α b) (G.α (G.σ⁻¹ b)) x))) = _
    have hαα : ∀ y : E × Bool, G.α (G.α y) = y := fun y => by rcases y with ⟨e, dir⟩; cases dir <;> rfl
    rw [hα_swap, hα_swap, hαα, hαα, hαα, hαα]
  have hσ₂_a : σ₂ a = a := by
    simp only [σ₂, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hab hσb_ne_a.symm, Equiv.swap_apply_left, hσ_inv]
  have hσ₂_b : σ₂ b = b := by
    simp only [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hne1 : G.σ⁻¹ b ≠ a := hσb_ne_a
    have hne2 : G.σ⁻¹ b ≠ G.σ⁻¹ a := fun h => hab (G.σ⁻¹.injective h).symm
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hσ_inv]
  refine ⟨by rw [hφ₂_eq]; simp [Equiv.Perm.mul_apply, hσ₂_b, a, b],
    by rw [hφ₂_eq]; simp [Equiv.Perm.mul_apply, hσ₂_a, a, b], ?_⟩
  intro P _ Q _ hsrc htgt hQ_ne hPQ G' d
  rw [hφ₂_eq]
  -- Show `((G'.σ x).1.1, (G'.σ x).2) = σ₂ (x.1.1, x.2)` for `x = G'.α d`
  let x := G'.α d
  have hα_x : (x.1.1, x.2) = G.α (d.1.1, d.2) := rfl
  change ((G'.σ x).1.1, (G'.σ x).2) = σ₂ (G.α (d.1.1, d.2))
  rw [← hα_x]
  set v' := G'.dartVertex x
  set x0 : E × Bool := (x.1.1, x.2)
  have hx0_v : G.dartVertex x0 = v'.1 := by
    rcases x with ⟨⟨e, he⟩, dir⟩; cases dir <;> rfl
  have hx0_ne_a : x0 ≠ a := fun h => hQ_ne x.1.1 x.1.2 (congrArg Prod.fst h)
  have hx0_ne_b : x0 ≠ b := fun h => hQ_ne x.1.1 x.1.2 (congrArg Prod.fst h)
  -- Identify `(G'.fiberList v').map embed` with `(G.fiberList v'.1).erase a` (or `.erase b`, or unchanged!)
  let emb : { e : E // Q e } × Bool → E × Bool := fun y => (y.1.1, y.2)
  have hemb_inj : Function.Injective emb := fun y₁ y₂ h => by
    rcases y₁ with ⟨⟨e₁, h1⟩, b₁⟩; rcases y₂ with ⟨⟨e₂, h2⟩, b₂⟩
    dsimp only [emb] at h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hang : ∀ y : { e : E // Q e } × Bool, G'.dartAngle y = G.dartAngle (emb y) := by
    rintro ⟨⟨_, _⟩, b⟩; cases b <;> rfl
  have hfib_map_pw : ((G'.fiberList v').map emb).Pairwise (fun u w => G.dartAngle u < G.dartAngle w) := by
    rw [List.pairwise_map]
    exact (G'.fiberList_pairwise_lt v').imp fun {u w} h => by simpa only [hang] using h
  have hmem_map : ∀ y : E × Bool, y ∈ (G'.fiberList v').map emb ↔
      y ∈ G.fiberList v'.1 ∧ y ≠ a ∧ y ≠ b := by
    intro y
    constructor
    · rintro hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      have hzv : G.dartVertex (emb z) = v'.1 := by
        have := (G'.mem_fiberList_iff v' z).mp hz
        rcases z with ⟨⟨e, he⟩, dir⟩; cases dir <;> exact congrArg Subtype.val this
      exact ⟨(G.mem_fiberList_iff v'.1 _).mpr hzv,
        fun h => hQ_ne z.1.1 z.1.2 (congrArg Prod.fst h),
        fun h => hQ_ne z.1.1 z.1.2 (congrArg Prod.fst h)⟩
    · rintro ⟨hy, hya, hyb⟩
      have hyv : G.dartVertex y = v'.1 := (G.mem_fiberList_iff v'.1 y).mp hy
      have hy_ne : y.1 ≠ e₀ := by
        intro he; rcases y with ⟨e, dir⟩; dsimp only at he; subst he
        cases dir
        · exact hyb rfl
        · exact hya rfl
      have hyQ : Q y.1 := by
        rcases y with ⟨e, dir⟩; cases dir
        · simp only [dartVertex, Bool.false_eq_true, ↓reduceIte] at hyv
          exact (hPQ e hy_ne).2.mp (hyv.symm ▸ v'.2)
        · simp only [dartVertex, ↓reduceIte] at hyv
          exact (hPQ e hy_ne).1.mp (hyv.symm ▸ v'.2)
      refine List.mem_map.mpr ⟨(⟨y.1, hyQ⟩, y.2), (G'.mem_fiberList_iff v' _).mpr ?_, rfl⟩
      apply Subtype.ext; rcases y with ⟨e, dir⟩; cases dir <;> exact hyv
  have hcy_map : emb (G'.σ x) = cycleOfListInv ((G'.fiberList v').map emb) x0 := by
    have hx_mem : x ∈ G'.fiberList v' := (G'.mem_fiberList_iff v' x).mpr rfl
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hx_mem
    have hnd' := G'.fiberList_nodup v'
    have hnd_m : ((G'.fiberList v').map emb).Nodup := hnd'.map hemb_inj
    change emb (cycleOfListInv (G'.fiberList v') x) = _
    have hx0_eq : x0 = ((G'.fiberList v').map emb)[j]'(by simp [hj]) := by
      simp [hj_eq, x0, emb]
    rw [← hj_eq, cycleOfListInv_getElem hnd' j hj, hx0_eq, cycleOfListInv_getElem hnd_m j (by simp [hj])]
    simp
  rw [show ((G'.σ x).1.1, (G'.σ x).2) = emb (G'.σ x) from rfl, hcy_map]
  have hfib_nd := G.fiberList_nodup v'.1
  have hfib_pw := G.fiberList_pairwise_lt v'.1
  by_cases hva : v'.1 = G.src e₀
  · have ha_mem : a ∈ G.fiberList v'.1 := (G.mem_fiberList_iff v'.1 a).mpr hva.symm
    have hb_not : b ∉ G.fiberList v'.1 := fun h => G.src_ne_tgt e₀ (hva.symm.trans ((G.mem_fiberList_iff v'.1 b).mp h).symm)
    have hlist_eq : (G'.fiberList v').map emb = (G.fiberList v'.1).erase a := by
      refine list_eq_of_pairwise_lt (f := G.dartAngle) hfib_map_pw (hfib_pw.sublist (List.erase_sublist)) ?_
      intro y; rw [hmem_map y]
      constructor
      · rintro ⟨hy, hya, _⟩; exact (List.mem_erase_of_ne hya).mpr hy
      · intro hy
        rcases (List.Nodup.mem_erase_iff hfib_nd).mp hy with ⟨hya, hy_mem⟩
        exact ⟨hy_mem, hya, fun h => hb_not (h ▸ hy_mem)⟩
    have hx0_mem : x0 ∈ G.fiberList v'.1 := (G.mem_fiberList_iff v'.1 x0).mpr hx0_v
    rw [hlist_eq]
    refine (cycleOfListInv_erase hfib_nd a ha_mem hx0_mem hx0_ne_a).trans ?_
    have hσ_eq : ∀ y : E × Bool, G.dartVertex y = v'.1 → cycleOfListInv (G.fiberList v'.1) y = G.σ y := by
      intro y hy; change cycleOfListInv (G.fiberList v'.1) y = cycleOfListInv (G.fiberList (G.dartVertex y)) y
      rw [hy]
    rw [hσ_eq x0 hx0_v, hσ_eq a hva.symm]
    -- Compare with `σ₂ x0`
    have hne_σb : x0 ≠ G.σ⁻¹ b := fun h => hb_not ((G.mem_fiberList_iff v'.1 b).mpr (by
      have h1 := G.dartVertex_σ (G.σ⁻¹ b); rw [hσ_inv, ← h, hx0_v] at h1; exact h1))
    simp only [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx0_ne_b hne_σb]
    by_cases hx_pre : G.σ x0 = a
    · have hxeq : x0 = G.σ⁻¹ a := Equiv.Perm.eq_inv_iff_eq.mpr hx_pre
      rw [if_pos hx_pre, hxeq, Equiv.swap_apply_right]
    · have hxne : x0 ≠ G.σ⁻¹ a := fun h => hx_pre (Equiv.Perm.eq_inv_iff_eq.mp h)
      rw [if_neg hx_pre, Equiv.swap_apply_of_ne_of_ne hx0_ne_a hxne]
  · by_cases hvb : v'.1 = G.tgt e₀
    · have hb_mem : b ∈ G.fiberList v'.1 := (G.mem_fiberList_iff v'.1 b).mpr hvb.symm
      have ha_not : a ∉ G.fiberList v'.1 := fun h => hva (((G.mem_fiberList_iff v'.1 a).mp h).symm)
      have hlist_eq : (G'.fiberList v').map emb = (G.fiberList v'.1).erase b := by
        refine list_eq_of_pairwise_lt (f := G.dartAngle) hfib_map_pw (hfib_pw.sublist (List.erase_sublist)) ?_
        intro y; rw [hmem_map y]
        constructor
        · rintro ⟨hy, _, hyb⟩; exact (List.mem_erase_of_ne hyb).mpr hy
        · intro hy
          rcases (List.Nodup.mem_erase_iff hfib_nd).mp hy with ⟨hyb, hy_mem⟩
          exact ⟨hy_mem, fun h => ha_not (h ▸ hy_mem), hyb⟩
      have hx0_mem : x0 ∈ G.fiberList v'.1 := (G.mem_fiberList_iff v'.1 x0).mpr hx0_v
      rw [hlist_eq]
      refine (cycleOfListInv_erase hfib_nd b hb_mem hx0_mem hx0_ne_b).trans ?_
      have hσ_eq : ∀ y : E × Bool, G.dartVertex y = v'.1 → cycleOfListInv (G.fiberList v'.1) y = G.σ y := by
        intro y hy; change cycleOfListInv (G.fiberList v'.1) y = cycleOfListInv (G.fiberList (G.dartVertex y)) y
        rw [hy]
      rw [hσ_eq x0 hx0_v, hσ_eq b hvb.symm]
      have hne_σa : x0 ≠ G.σ⁻¹ a := fun h => hva (by
        have h1 := G.dartVertex_σ (G.σ⁻¹ a); rw [hσ_inv, ← h, hx0_v] at h1; exact h1.symm)
      simp only [σ₂, Equiv.Perm.mul_apply]
      by_cases hx_pre : G.σ x0 = b
      · have hxeq : x0 = G.σ⁻¹ b := Equiv.Perm.eq_inv_iff_eq.mpr hx_pre
        rw [if_pos hx_pre, hxeq, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hab.symm hσa_ne_b.symm]
      · have hxne : x0 ≠ G.σ⁻¹ b := fun h => hx_pre (Equiv.Perm.eq_inv_iff_eq.mp h)
        rw [if_neg hx_pre, Equiv.swap_apply_of_ne_of_ne hx0_ne_b hxne,
          Equiv.swap_apply_of_ne_of_ne hx0_ne_a hne_σa]
    · -- `v'.1 ∉ {src e₀, tgt e₀}`: fiber list unchanged!
      have ha_not : a ∉ G.fiberList v'.1 := fun h => hva (((G.mem_fiberList_iff v'.1 a).mp h).symm)
      have hb_not : b ∉ G.fiberList v'.1 := fun h => hvb (((G.mem_fiberList_iff v'.1 b).mp h).symm)
      have hlist_eq : (G'.fiberList v').map emb = G.fiberList v'.1 := by
        refine list_eq_of_pairwise_lt (f := G.dartAngle) hfib_map_pw hfib_pw ?_
        intro y; rw [hmem_map y]
        exact ⟨fun h => h.1, fun hy => ⟨hy, fun h => ha_not (h ▸ hy), fun h => hb_not (h ▸ hy)⟩⟩
      rw [hlist_eq]
      have hσ_eq : cycleOfListInv (G.fiberList v'.1) x0 = G.σ x0 := by
        change cycleOfListInv (G.fiberList v'.1) x0 = cycleOfListInv (G.fiberList (G.dartVertex x0)) x0
        rw [hx0_v]
      rw [hσ_eq]
      have hne_σa : x0 ≠ G.σ⁻¹ a := fun h => hva (by
        have h1 := G.dartVertex_σ (G.σ⁻¹ a); rw [hσ_inv, ← h, hx0_v] at h1; exact h1.symm)
      have hne_σb : x0 ≠ G.σ⁻¹ b := fun h => hvb (by
        have h1 := G.dartVertex_σ (G.σ⁻¹ b); rw [hσ_inv, ← h, hx0_v] at h1; exact h1.symm)
      simp only [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx0_ne_b hne_σb,
        Equiv.swap_apply_of_ne_of_ne hx0_ne_a hne_σa]

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
