/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodExtMinRes
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtSpinBase

/-!
# Global 4-Periodic `𝒜`-Resolution of `𝒜 ⊗_{𝒜(1)} ℰ(0)` and Truncated `Ext` Bridge

Constructs the global finite-type free `𝒜`-resolution of `𝒜 ⊗_{𝒜(1)} ℰ(0)` (where
`ℰ(0) = 𝒜(1)/(Sq², Sq²Sq¹)` is the 2-dimensional `𝒜(1)`-module concentrated in degrees `0, 1`
with `Sq¹ x₀ = x₁`, `Sq² = 0`) and bridges truncated minimal `𝒜(1)`-resolutions to `globalResExt`:

1. `e0Module`, `e0Gens`, `e0GlobalRes`: exact 4-periodic resolution of `𝒜 ⊗_{𝒜(1)} ℰ(0)` with
   generator degrees `[12q]`, `[12q+2, 12q+3]`, `[12q+4, 12q+5]`, `[12q+7]` in homological degree
   `4q + r`.
2. `e0GlobalRes_ext_subsingleton`: `Ext_𝒜^{s,t}(𝒜 ⊗_{𝒜(1)} ℰ(0), 𝔽₂) = 0` whenever `t ∉ e0Gens s`.
3. `globalResExt_equiv_minimalA1Ext`: canonical isomorphism
   `globalResExt P trivialAModule s t ≃ₗ[ZMod 2] R.ext s t` for any `R : MinimalA1Resolution M S T`
   and `P : GlobalFreeAResolution (induceA1ToA M)` in range `s < S, t ≤ T`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators
open SymmetryPhysics.Topology.SteenrodA1Algebra
open SymmetryPhysics.Topology.AdamsExtSpin

/-! ### Part 1: The `𝒜(1)`-Module `ℰ(0)` and Shifted Free-Resolution Exactness -/

/-- The 2-dimensional `𝒜(1)`-module `ℰ(0) = 𝒜(1)/(Sq², Sq²Sq¹)` in degrees `0` and `1`,
with `Sq¹ : ℰ(0)₀ ≃ ℰ(0)₁` and `Sq² = 0`. -/
def e0Module : GradedA1Module where
  carrier t := PLift (t = 0 ∨ t = 1) → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t :=
    { toFun := fun f _ => if h0 : t = 0 then f ⟨Or.inl h0⟩ else 0
      map_add' := fun _ _ => funext fun _ => by split_ifs <;> simp
      map_smul' := fun _ _ => funext fun _ => by split_ifs <;> simp }
  actSq2 _ := 0
  sq1_sq1 t _ := funext fun _ => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact dif_neg (Nat.succ_ne_zero t)
  sq2_sq2 _ _ := rfl

private lemma freeA1Sum_subsingleton_of_gt {L : List ℕ} {t : ℕ} (h : ∀ d ∈ L, d + 6 < t) :
    Subsingleton ((freeA1Sum L).carrier t) :=
  ⟨fun _ _ => funext fun i => funext fun ⟨b, hb⟩ => by
    have h1 := h (L.get i) (List.get_mem L i)
    have h2 : basisDeg b ≤ 6 := by fin_cases b <;> decide
    omega⟩

private lemma freeA1Sum_subsingleton_of_lt {L : List ℕ} {m t : ℕ} (ht : t < m) :
    Subsingleton ((freeA1Sum (L.map (· + m))).carrier t) :=
  ⟨fun _ _ => funext fun i => funext fun ⟨b, hb⟩ => by
    have hi : (L.map (· + m)).get i = L.get ⟨i.1, by simpa using i.2⟩ + m := by
      simp [List.get_eq_getElem]
    omega⟩

private def shiftFreeCarrierEquivA1 (L : List ℕ) (m t : ℕ) (hm : m ≤ t) :
    (freeA1Sum (L.map (· + m))).carrier t ≃ₗ[ZMod 2] (freeA1Sum L).carrier (t - m) where
  toFun v i b := v ⟨i.1, by simp⟩ ⟨b.1, by
    have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb ⊢; omega⟩
  invFun w i b := w ⟨i.1, by simpa using i.2⟩ ⟨b.1, by
    have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb ⊢; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun _ => funext fun _ => rfl
  right_inv _ := funext fun _ => funext fun _ => rfl

private lemma shiftFreeCarrierEquivA1_mkFreeHom (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool)
    (m t : ℕ) (hm : m ≤ t) (v : (freeA1Sum (L₁.map (· + m))).carrier t) :
    shiftFreeCarrierEquivA1 L₂ m t hm ((mkFreeHom (L₁.map (· + m)) (L₂.map (· + m)) spec).toFun t v) =
      (mkFreeHom L₁ L₂ spec).toFun (t - m) (shiftFreeCarrierEquivA1 L₁ m t hm v) := by
  have hact : ∀ (L : List ℕ) (b : Fin 8) (q : ℕ) (hq : m ≤ q) (u : (freeA1Sum (L.map (· + m))).carrier q),
      shiftFreeCarrierEquivA1 L m (q + basisDeg b) (by omega) ((freeA1Sum (L.map (· + m))).actBasis b q u) =
        (freeA1Sum L).castDeg (by omega : q - m + basisDeg b = q + basisDeg b - m)
          ((freeA1Sum L).actBasis b (q - m) (shiftFreeCarrierEquivA1 L m q hq u)) := by
    intro L b q hq u; funext j ⟨c, hc⟩
    have hcast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z : (freeA1Sum L).carrier a₁) (j : Fin L.length)
        (c : { b : Fin 8 // L.get j + basisDeg b = a₂ }),
        (freeA1Sum L).castDeg h z j c = z j ⟨c.1, c.2.trans h.symm⟩ := by rintro _ _ rfl _ _ _; rfl
    rw [hcast, freeA1Sum_actBasis, freeA1Gen_actBasis]
    change (freeA1Sum (L.map (· + m))).actBasis b q u ⟨j.1, by simp⟩ _ = _
    rw [freeA1Sum_actBasis, freeA1Gen_actBasis]
    simp only [freeA1ActFun]
    refine Finset.sum_bij (fun a _ => ⟨a.1, by
      have ha := a.2; simp only [List.get_eq_getElem, List.getElem_map] at ha ⊢; omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (by injection h))
      (fun a _ => ⟨⟨a.1, by have ha := a.2; simp only [List.get_eq_getElem, List.getElem_map] at ha ⊢; omega⟩,
        Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun a _ => by split_ifs <;> rfl)
  have hgen : ∀ i : Fin (L₁.map (· + m)).length,
      let i' : Fin L₁.length := ⟨i.1, by simpa using i.2⟩
      shiftFreeCarrierEquivA1 L₂ m ((L₁.map (· + m)).get i) (by simp only [List.get_eq_getElem, List.getElem_map]; omega)
        ((mkFreeHom (L₁.map (· + m)) (L₂.map (· + m)) spec).toFun ((L₁.map (· + m)).get i)
          (freeA1SumGen (L₁.map (· + m)) i)) =
        (freeA1Sum L₂).castDeg (by simp only [List.get_eq_getElem, List.getElem_map]; change L₁[i.1] = L₁[i.1] + m - m; omega)
          ((mkFreeHom L₁ L₂ spec).toFun (L₁.get i') (freeA1SumGen L₁ i')) := fun i => by
    intro i'
    have h1 : (mkFreeHom (L₁.map (· + m)) (L₂.map (· + m)) spec).toFun ((L₁.map (· + m)).get i)
        (freeA1SumGen (L₁.map (· + m)) i) = specImgs (L₁.map (· + m)) (L₂.map (· + m)) spec i :=
      congrFun ((freeA1SumHomEquiv (L₁.map (· + m)) (freeA1Sum (L₂.map (· + m)))).right_inv _) i
    have h2 : (mkFreeHom L₁ L₂ spec).toFun (L₁.get i') (freeA1SumGen L₁ i') = specImgs L₁ L₂ spec i' :=
      congrFun ((freeA1SumHomEquiv L₁ (freeA1Sum L₂)).right_inv _) i'
    rw [h1, h2]; funext j ⟨c, hc⟩
    have hcast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z : (freeA1Sum L₂).carrier a₁) (j : Fin L₂.length)
        (c : { b : Fin 8 // L₂.get j + basisDeg b = a₂ }),
        (freeA1Sum L₂).castDeg h z j c = z j ⟨c.1, c.2.trans h.symm⟩ := by rintro _ _ rfl _ _ _; rfl
    rw [hcast]; rfl
  conv_lhs => rw [freeA1Sum_decomp (L₁.map (· + m)) t v]
  conv_rhs => rw [freeA1Sum_decomp L₁ (t - m) (shiftFreeCarrierEquivA1 L₁ m t hm v)]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by injection h))
    (fun i _ => ⟨⟨i.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_bij (fun b _ => ⟨b.1, by
      have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb ⊢; omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (by injection h))
    (fun b _ => ⟨⟨b.1, by have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb ⊢; omega⟩,
      Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun b _ => ?_)
  rw [map_smul, map_smul, map_smul]; congr 1
  rw [(mkFreeHom (L₁.map (· + m)) (L₂.map (· + m)) spec).map_castDeg,
    (mkFreeHom (L₁.map (· + m)) (L₂.map (· + m)) spec).map_basis,
    (mkFreeHom L₁ L₂ spec).map_castDeg, (mkFreeHom L₁ L₂ spec).map_basis]
  have hsh_cast : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (hm1 : m ≤ a₁) (hm2 : m ≤ a₂)
      (z : (freeA1Sum (L₂.map (· + m))).carrier a₁),
      shiftFreeCarrierEquivA1 L₂ m a₂ hm2 ((freeA1Sum (L₂.map (· + m))).castDeg ha z) =
        (freeA1Sum L₂).castDeg (congrArg (· - m) ha) (shiftFreeCarrierEquivA1 L₂ m a₁ hm1 z) := by
    rintro _ _ rfl _ _ _; rfl
  have hact_cast : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (z : (freeA1Sum L₂).carrier a₁),
      (freeA1Sum L₂).actBasis b.1 a₂ ((freeA1Sum L₂).castDeg ha z) =
        (freeA1Sum L₂).castDeg (congrArg (· + basisDeg b.1) ha) ((freeA1Sum L₂).actBasis b.1 a₁ z) := by
    rintro _ _ rfl _; rfl
  rw [hsh_cast _ (by simp only [List.get_eq_getElem, List.getElem_map]; omega) hm,
    hact L₂ b.1 _ (by simp only [List.get_eq_getElem, List.getElem_map]; omega),
    hgen i, hact_cast, (freeA1Sum L₂).castDeg_trans, (freeA1Sum L₂).castDeg_trans]

private lemma exactA1Step_of_shift_check (L₁ L₂ L₃ : List ℕ) (spec₁ spec₂ : ℕ → ℕ → Fin 8 → Bool)
    (T : ℕ) (hchk : checkExactUpTo L₁ L₂ L₃ spec₁ spec₂ T = true) (hmax : ∀ d ∈ L₂, d + 6 ≤ T)
    (m t : ℕ) :
    LinearMap.range ((mkFreeHom (L₁.map (· + m)) (L₂.map (· + m)) spec₁).toFun t) =
      LinearMap.ker ((mkFreeHom (L₂.map (· + m)) (L₃.map (· + m)) spec₂).toFun t) := by
  by_cases hm : m ≤ t
  · have hex0 : LinearMap.range ((mkFreeHom L₁ L₂ spec₁).toFun (t - m)) =
        LinearMap.ker ((mkFreeHom L₂ L₃ spec₂).toFun (t - m)) := by
      by_cases hle : t - m ≤ T
      · exact exactA1Step_of_checkExactUpTo L₁ L₂ L₃ spec₁ spec₂ T hchk (t - m) hle
      · have := freeA1Sum_subsingleton_of_gt (L := L₂) (t := t - m) fun d hd => by have := hmax d hd; omega
        ext x; simp [Subsingleton.elim x 0]
    let e1 := shiftFreeCarrierEquivA1 L₁ m t hm
    let e2 := shiftFreeCarrierEquivA1 L₂ m t hm
    let e3 := shiftFreeCarrierEquivA1 L₃ m t hm
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    have hker : (mkFreeHom (L₂.map (· + m)) (L₃.map (· + m)) spec₂).toFun t v = 0 ↔
        (mkFreeHom L₂ L₃ spec₂).toFun (t - m) (e2 v) = 0 := by
      rw [← shiftFreeCarrierEquivA1_mkFreeHom L₂ L₃ spec₂ m t hm v]
      exact ⟨fun h => by rw [h, map_zero], fun h => e3.injective (h.trans (map_zero e3).symm)⟩
    rw [hker, ← LinearMap.mem_ker, ← hex0, LinearMap.mem_range]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨e1 u, (shiftFreeCarrierEquivA1_mkFreeHom L₁ L₂ spec₁ m t hm u).symm⟩
    · rintro ⟨u, hu⟩; refine ⟨e1.symm u, e2.injective ?_⟩
      rw [shiftFreeCarrierEquivA1_mkFreeHom, e1.apply_symm_apply, hu]
  · have := freeA1Sum_subsingleton_of_lt (L := L₂) (m := m) (t := t) (by omega)
    ext x; simp [Subsingleton.elim x 0]

/-! ### Part 2: 4-Periodic Exact Global Resolution of `𝒜 ⊗_{𝒜(1)} ℰ(0)` -/

/-- Generator degrees of the minimal 4-periodic `𝒜(1)`-resolution of `ℰ(0)`. -/
def e0Gens (s : ℕ) : List ℕ :=
  let q := s / 4
  match s % 4 with
  | 0 => [12 * q]
  | 1 => [12 * q + 2, 12 * q + 3]
  | 2 => [12 * q + 4, 12 * q + 5]
  | _ => [12 * q + 7]

/-- Degreewise generator multiplicity of `e0GlobalRes`. -/
def e0Mult (s d : ℕ) : ℕ := if d ∈ e0Gens s then 1 else 0

lemma e0Gens_nodup (s : ℕ) : (e0Gens s).Nodup := by
  unfold e0Gens; generalize s / 4 = q
  have : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [h]

private def e0Spec (r : ℕ) : ℕ → ℕ → Fin 8 → Bool :=
  match r % 4 with
  | 0 => fun i j b => (i == 0 && j == 0 && b == 2) || (i == 1 && j == 0 && b == 4)
  | 1 => fun i j b => (i == 0 && j == 0 && b == 2) || (i == 0 && j == 1 && b == 1) || (i == 1 && j == 1 && b == 2)
  | 2 => fun i j b => (i == 0 && j == 0 && b == 3) || (i == 0 && j == 1 && b == 2)
  | _ => fun i j b => i == 0 && j == 0 && b == 6

private def e0AugA1 : A1Hom (freeA1Sum [0]) e0Module where
  toFun t :=
    { toFun := fun v ⟨ht⟩ =>
        if h0 : t = 0 then v ⟨0, by decide⟩ ⟨0, by simp [h0]⟩
        else v ⟨0, by decide⟩ ⟨1, by rcases ht with rfl | rfl; exact absurd rfl h0; rfl⟩
      map_add' := fun _ _ => funext fun ⟨ht⟩ => by split_ifs <;> rfl
      map_smul' := fun _ _ => funext fun ⟨ht⟩ => by split_ifs <;> rfl }
  map_sq1 t v := funext fun ⟨ht⟩ => by
    rcases ht with h0 | h1
    · omega
    · have ht0 : t = 0 := by omega
      subst ht0
      change (freeA1Sum [0]).actSq1 0 v ⟨0, by decide⟩ ⟨1, rfl⟩ = v ⟨0, by decide⟩ ⟨0, rfl⟩
      change freeA1ActFun 0 1 0 (v ⟨0, by decide⟩) ⟨1, rfl⟩ = v ⟨0, by decide⟩ ⟨0, rfl⟩
      simp only [freeA1ActFun]
      rw [Finset.sum_eq_single ⟨0, rfl⟩]
      · simp [basisMul]
      · intro b _ hb; exfalso; apply hb; apply Subtype.ext
        rcases b with ⟨⟨val, hlt⟩, hb'⟩; interval_cases val <;> first | rfl | exact absurd hb' (by decide +revert)
      · intro h; exact absurd (Finset.mem_univ _) h
  map_sq2 t v := funext fun ⟨ht⟩ => by omega

private lemma e0AugA1_surj (t : ℕ) : Function.Surjective (e0AugA1.toFun t) := fun y => by
  by_cases h0 : t = 0
  · subst h0; refine ⟨y ⟨Or.inl rfl⟩ • freeA1SumGen [0] ⟨0, by decide⟩, funext fun ⟨_⟩ => ?_⟩
    rw [map_smul]; change y ⟨Or.inl rfl⟩ * (freeA1SumGen [0] ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, rfl⟩) = _
    simp [freeA1SumGen]
  · by_cases h1 : t = 1
    · subst h1
      refine ⟨y ⟨Or.inr rfl⟩ • (freeA1Sum [0]).actSq1 0 (freeA1SumGen [0] ⟨0, by decide⟩), funext fun ⟨_⟩ => ?_⟩
      rw [map_smul, e0AugA1.map_sq1]
      change y ⟨Or.inr rfl⟩ * (freeA1SumGen [0] ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, rfl⟩) = _
      simp [freeA1SumGen]
    · exact ⟨0, funext fun ⟨ht⟩ => False.elim (ht.elim h0 h1)⟩

private lemma e0AugA1_exact (t : ℕ) :
    LinearMap.range ((mkFreeHom [2, 3] [0] (e0Spec 0)).toFun t) = LinearMap.ker (e0AugA1.toFun t) := by
  by_cases h01 : t = 0 ∨ t = 1
  · have : Subsingleton ((freeA1Sum [2, 3]).carrier t) := ⟨fun _ _ => funext fun i => funext fun ⟨b, hb⟩ => by
      have hi : ([2, 3] : List ℕ).get i ≥ 2 := by fin_cases i <;> decide
      omega⟩
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩; rw [Subsingleton.elim u 0, map_zero, map_zero]
    · intro hv; refine ⟨0, ?_⟩; rw [map_zero]; symm; funext i ⟨b, hb⟩
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.2); subst hi
      rcases h01 with rfl | rfl
      · have hb0 : b = 0 := by rcases b with ⟨val, hlt⟩; interval_cases val <;> first | rfl | exact absurd hb (by decide +revert)
        subst hb0; exact congrFun hv ⟨Or.inl rfl⟩
      · have hb1 : b = 1 := by rcases b with ⟨val, hlt⟩; interval_cases val <;> first | rfl | exact absurd hb (by decide +revert)
        subst hb1; exact congrFun hv ⟨Or.inr rfl⟩
  · have hker_top : LinearMap.ker (e0AugA1.toFun t) = ⊤ :=
      LinearMap.ker_eq_top.mpr <| LinearMap.ext fun _ => funext fun ⟨ht⟩ => False.elim (h01 ht)
    rw [hker_top]; ext v; simp only [Submodule.mem_top, iff_true]
    have hact_gen : ∀ (d : Fin 8) (j : Fin [0].length) (c : { c : Fin 8 // [0].get j + basisDeg c = 0 + basisDeg d }),
        (freeA1Sum [0]).actBasis d 0 (freeA1SumGen [0] ⟨0, by decide⟩) j c = if d = c.1 then 1 else 0 := by
      intro d j ⟨c, hc⟩
      have hj : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp j.2); subst hj
      rw [freeA1Sum_actBasis, freeA1Gen_actBasis]; simp only [freeA1ActFun]
      rw [Finset.sum_eq_single ⟨0, rfl⟩]
      · have hmul0 : basisMul d 0 = some d := by fin_cases d <;> rfl
        rw [hmul0]; simp [freeA1SumGen]
      · intro a _ ha; exfalso; apply ha; apply Subtype.ext
        rcases a with ⟨⟨val, hlt⟩, ha'⟩; interval_cases val <;> first | rfl | exact absurd ha' (by decide +revert)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hact_mul_gen : ∀ (c d b : Fin 8) (hcd : basisMul c d = some b)
        (hdeg : 0 + basisDeg d + basisDeg c = 0 + basisDeg b),
        (freeA1Sum [0]).castDeg hdeg
          ((freeA1Sum [0]).actBasis c (0 + basisDeg d) ((freeA1Sum [0]).actBasis d 0 (freeA1SumGen [0] ⟨0, by decide⟩))) =
          (freeA1Sum [0]).actBasis b 0 (freeA1SumGen [0] ⟨0, by decide⟩) := by
      intro c d b hcd hdeg; funext j ⟨e, he⟩
      have hj : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp j.2); subst hj
      have hcast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z : (freeA1Sum [0]).carrier a₁) (j : Fin [0].length)
          (e : { e : Fin 8 // [0].get j + basisDeg e = a₂ }),
          (freeA1Sum [0]).castDeg h z j e = z j ⟨e.1, e.2.trans h.symm⟩ := by rintro _ _ rfl _ _ _; rfl
      rw [hcast, hact_gen, freeA1Sum_actBasis, freeA1Gen_actBasis]; simp only [freeA1ActFun]
      rw [Finset.sum_eq_single ⟨d, rfl⟩]
      · rw [hcd, hact_gen]; simp
      · intro a _ ha; rw [hact_gen]; simp [show d ≠ a.1 from fun h => ha (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsurj : ∀ (b : Fin 8) (hb : [0].get ⟨0, by decide⟩ + basisDeg b = t),
        ∃ u : (freeA1Sum [2, 3]).carrier t, (mkFreeHom [2, 3] [0] (e0Spec 0)).toFun t u =
          (freeA1Sum [0]).castDeg hb ((freeA1Sum [0]).actBasis b 0 (freeA1SumGen [0] ⟨0, by decide⟩)) := by
      intro b hb
      have hgen0 : (mkFreeHom [2, 3] [0] (e0Spec 0)).toFun 2 (freeA1SumGen [2, 3] ⟨0, by decide⟩) =
          (freeA1Sum [0]).actBasis 2 0 (freeA1SumGen [0] ⟨0, by decide⟩) := by
        have h := congrFun ((freeA1SumHomEquiv [2, 3] (freeA1Sum [0])).right_inv (specImgs [2, 3] [0] (e0Spec 0))) ⟨0, by decide⟩
        rw [show (mkFreeHom [2, 3] [0] (e0Spec 0)).toFun 2 (freeA1SumGen [2, 3] ⟨0, by decide⟩) = specImgs [2, 3] [0] (e0Spec 0) ⟨0, by decide⟩ from h]
        funext j ⟨c, hc⟩; have hj : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp j.2); subst hj
        trans (if (2 : Fin 8) = c then (1 : ZMod 2) else 0)
        · rcases c with ⟨val, hlt⟩; interval_cases val <;> simp [specImgs, e0Spec]
        · exact (hact_gen 2 ⟨0, by decide⟩ ⟨c, hc⟩).symm
      have hgen1 : (mkFreeHom [2, 3] [0] (e0Spec 0)).toFun 3 (freeA1SumGen [2, 3] ⟨1, by decide⟩) =
          (freeA1Sum [0]).actBasis 4 0 (freeA1SumGen [0] ⟨0, by decide⟩) := by
        have h := congrFun ((freeA1SumHomEquiv [2, 3] (freeA1Sum [0])).right_inv (specImgs [2, 3] [0] (e0Spec 0))) ⟨1, by decide⟩
        rw [show (mkFreeHom [2, 3] [0] (e0Spec 0)).toFun 3 (freeA1SumGen [2, 3] ⟨1, by decide⟩) = specImgs [2, 3] [0] (e0Spec 0) ⟨1, by decide⟩ from h]
        funext j ⟨c, hc⟩; have hj : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp j.2); subst hj
        trans (if (4 : Fin 8) = c then (1 : ZMod 2) else 0)
        · rcases c with ⟨val, hlt⟩; interval_cases val <;> simp [specImgs, e0Spec]
        · exact (hact_gen 4 ⟨0, by decide⟩ ⟨c, hc⟩).symm
      have hact_cast : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (c : Fin 8) (z : (freeA1Sum [0]).carrier a₁),
          (freeA1Sum [0]).actBasis c a₂ ((freeA1Sum [0]).castDeg ha z) =
            (freeA1Sum [0]).castDeg (congrArg (· + basisDeg c) ha) ((freeA1Sum [0]).actBasis c a₁ z) := by
        rintro _ _ rfl _ _; rfl
      have hfac : ∀ (i : Fin 2) (c d : Fin 8) (hcd : basisMul c d = some b)
          (hi_eq : ([2, 3] : List ℕ).get i = 0 + basisDeg d)
          (hgen_i : (mkFreeHom [2, 3] [0] (e0Spec 0)).toFun (([2, 3] : List ℕ).get i) (freeA1SumGen [2, 3] i) =
            (freeA1Sum [0]).castDeg hi_eq.symm ((freeA1Sum [0]).actBasis d 0 (freeA1SumGen [0] ⟨0, by decide⟩))),
          ∃ u : (freeA1Sum [2, 3]).carrier t, (mkFreeHom [2, 3] [0] (e0Spec 0)).toFun t u =
            (freeA1Sum [0]).castDeg hb ((freeA1Sum [0]).actBasis b 0 (freeA1SumGen [0] ⟨0, by decide⟩)) := by
        intro i c d hcd hi_eq hgen_i
        have hdeg := basisMul_deg c d b hcd; have hb' : 0 + basisDeg b = t := hb
        refine ⟨(freeA1Sum [2, 3]).castDeg (by omega)
          ((freeA1Sum [2, 3]).actBasis c (([2, 3] : List ℕ).get i) (freeA1SumGen [2, 3] i)), ?_⟩
        rw [(mkFreeHom [2, 3] [0] (e0Spec 0)).map_castDeg, (mkFreeHom [2, 3] [0] (e0Spec 0)).map_basis, hgen_i,
          hact_cast, (freeA1Sum [0]).castDeg_trans,
          ← (freeA1Sum [0]).castDeg_trans (by omega : 0 + basisDeg d + basisDeg c = 0 + basisDeg b) hb',
          hact_mul_gen c d b hcd (by omega)]
      have hgen0' := hgen0.trans ((freeA1Sum [0]).castDeg_refl _ _).symm
      have hgen1' := hgen1.trans ((freeA1Sum [0]).castDeg_refl _ _).symm
      fin_cases b
      · simp [basisDeg] at hb; omega
      · simp [basisDeg] at hb; omega
      · exact hfac ⟨0, by decide⟩ 0 2 rfl rfl hgen0'
      · exact hfac ⟨0, by decide⟩ 1 2 rfl rfl hgen0'
      · exact hfac ⟨1, by decide⟩ 0 4 rfl rfl hgen1'
      · exact hfac ⟨0, by decide⟩ 2 2 rfl rfl hgen0'
      · exact hfac ⟨0, by decide⟩ 4 2 rfl rfl hgen0'
      · exact hfac ⟨0, by decide⟩ 5 2 rfl rfl hgen0'
    rw [freeA1Sum_decomp [0] t v]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun b _ => ?_
    have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.2); subst hi
    obtain ⟨u, hu⟩ := hsurj b.1 b.2
    exact ⟨v ⟨0, by decide⟩ b • u, by rw [map_smul, hu]; rfl⟩

private lemma e0_exact_0 : checkExactUpTo [4, 5] [2, 3] [0] (e0Spec 1) (e0Spec 0) 9 = true := by decide
private lemma e0_exact_1 : checkExactUpTo [7] [4, 5] [2, 3] (e0Spec 2) (e0Spec 1) 11 = true := by decide
private lemma e0_exact_2 : checkExactUpTo [12] [7] [4, 5] (e0Spec 3) (e0Spec 2) 13 = true := by decide
private lemma e0_exact_3 : checkExactUpTo [14, 15] [12] [7] (e0Spec 0) (e0Spec 3) 18 = true := by decide

private lemma e0Diff_exact (s t : ℕ) :
    LinearMap.range ((mkFreeHom (e0Gens (s + 2)) (e0Gens (s + 1)) (e0Spec (s + 1))).toFun t) =
      LinearMap.ker ((mkFreeHom (e0Gens (s + 1)) (e0Gens s) (e0Spec s)).toFun t) := by
  let q := s / 4
  have hmod : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · rw [show e0Gens s = ([0] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, h],
      show e0Gens (s + 1) = ([2, 3] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, show (s + 1) / 4 = q by omega, show (s + 1) % 4 = 1 by omega]; omega,
      show e0Gens (s + 2) = ([4, 5] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, show (s + 2) / 4 = q by omega, show (s + 2) % 4 = 2 by omega]; omega,
      show e0Spec s = e0Spec 0 by simp [e0Spec, h], show e0Spec (s + 1) = e0Spec 1 by simp [e0Spec, show (s + 1) % 4 = 1 by omega]]
    exact exactA1Step_of_shift_check [4, 5] [2, 3] [0] (e0Spec 1) (e0Spec 0) 9 e0_exact_0 (by decide) (12 * q) t
  · rw [show e0Gens s = ([2, 3] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, h]; omega,
      show e0Gens (s + 1) = ([4, 5] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, show (s + 1) / 4 = q by omega, show (s + 1) % 4 = 2 by omega]; omega,
      show e0Gens (s + 2) = ([7] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, show (s + 2) / 4 = q by omega, show (s + 2) % 4 = 3 by omega]; omega,
      show e0Spec s = e0Spec 1 by simp [e0Spec, h], show e0Spec (s + 1) = e0Spec 2 by simp [e0Spec, show (s + 1) % 4 = 2 by omega]]
    exact exactA1Step_of_shift_check [7] [4, 5] [2, 3] (e0Spec 2) (e0Spec 1) 11 e0_exact_1 (by decide) (12 * q) t
  · rw [show e0Gens s = ([4, 5] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, h]; omega,
      show e0Gens (s + 1) = ([7] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, show (s + 1) / 4 = q by omega, show (s + 1) % 4 = 3 by omega]; omega,
      show e0Gens (s + 2) = ([12] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, show (s + 2) / 4 = q + 1 by omega, show (s + 2) % 4 = 0 by omega]; omega,
      show e0Spec s = e0Spec 2 by simp [e0Spec, h], show e0Spec (s + 1) = e0Spec 3 by simp [e0Spec, show (s + 1) % 4 = 3 by omega]]
    exact exactA1Step_of_shift_check [12] [7] [4, 5] (e0Spec 3) (e0Spec 2) 13 e0_exact_2 (by decide) (12 * q) t
  · rw [show e0Gens s = ([7] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, h]; omega,
      show e0Gens (s + 1) = ([12] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, show (s + 1) / 4 = q + 1 by omega, show (s + 1) % 4 = 0 by omega]; omega,
      show e0Gens (s + 2) = ([14, 15] : List ℕ).map (· + 12 * q) by simp [e0Gens, q, show (s + 2) / 4 = q + 1 by omega, show (s + 2) % 4 = 1 by omega]; omega,
      show e0Spec s = e0Spec 3 by simp [e0Spec, h], show e0Spec (s + 1) = e0Spec 0 by simp [e0Spec, show (s + 1) % 4 = 0 by omega]]
    exact exactA1Step_of_shift_check [14, 15] [12] [7] (e0Spec 0) (e0Spec 3) 18 e0_exact_3 (by decide) (12 * q) t

private noncomputable def freeASumToAFType (L : List ℕ) :
    AHom (freeASum L) (freeAFType fun d => if d ∈ L then 1 else 0) :=
  (freeASumHomEquiv L _).symm fun i =>
    freeAFTypeGen (fun d => if d ∈ L then 1 else 0) (L.get i) ⟨0, by simp⟩

private noncomputable def freeAFTypeToASum (L : List ℕ) :
    AHom (freeAFType fun d => if d ∈ L then 1 else 0) (freeASum L) :=
  (freeAFTypeHomEquiv (fun d => if d ∈ L then 1 else 0) (freeASum L)).symm fun d i =>
    if hd : d ∈ L then
      (freeASum L).castDeg (List.getElem_idxOf (List.idxOf_lt_length_of_mem hd))
        (freeASumGen L ⟨L.idxOf d, List.idxOf_lt_length_of_mem hd⟩)
    else Fin.elim0 (finCongr (by simp [hd]) i)

private lemma freeAFTypeHomEquiv_symm_gen_aux {g : ℕ → ℕ} {N : GradedAModule}
    (F : ∀ d, Fin (g d) → N.carrier d) (d : ℕ) (i : Fin (g d)) :
    ((freeAFTypeHomEquiv g N).symm F).toFun d (freeAFTypeGen g d i) = F d i :=
  congrFun (congrFun ((freeAFTypeHomEquiv g N).apply_symm_apply F) d) i

private lemma freeASum_freeAFType_inv (L : List ℕ) (hL : L.Nodup) :
    (freeAFTypeToASum L).comp (freeASumToAFType L) = AHom.id (freeASum L) ∧
    (freeASumToAFType L).comp (freeAFTypeToASum L) = AHom.id (freeAFType fun d => if d ∈ L then 1 else 0) := by
  constructor
  · apply (freeASumHomEquiv L _).injective; funext i
    change (freeAFTypeToASum L).toFun (L.get i) ((freeASumToAFType L).toFun (L.get i) (freeASumGen L i)) = freeASumGen L i
    rw [freeASumToAFType, freeASumHomEquiv_symm_gen, freeAFTypeToASum, freeAFTypeHomEquiv_symm_gen_aux,
      dif_pos (List.get_mem L i)]
    have hidx : (⟨L.idxOf (L.get i), List.idxOf_lt_length_of_mem (List.get_mem L i)⟩ : Fin L.length) = i :=
      Fin.ext (by simpa [List.get_eq_getElem] using List.Nodup.idxOf_getElem hL i.1 i.2)
    have hgen_eq : ∀ (j : Fin L.length) (h : L.get j = L.get i), j = i →
        (freeASum L).castDeg h (freeASumGen L j) = freeASumGen L i := by
      rintro j _ rfl; exact (freeASum L).castDeg_refl _ _
    exact hgen_eq _ _ hidx
  · apply (freeAFTypeHomEquiv _ _).injective; funext d; funext i
    change (freeASumToAFType L).toFun d ((freeAFTypeToASum L).toFun d (freeAFTypeGen _ d i)) = freeAFTypeGen _ d i
    rw [freeAFTypeToASum, freeAFTypeHomEquiv_symm_gen_aux]
    by_cases hd : d ∈ L
    · rw [dif_pos hd, (freeASumToAFType L).map_castDeg]
      change (freeAFType _).castDeg _ ((freeASumToAFType L).toFun (L.get ⟨L.idxOf d, List.idxOf_lt_length_of_mem hd⟩)
        (freeASumGen L ⟨L.idxOf d, List.idxOf_lt_length_of_mem hd⟩)) = _
      rw [freeASumToAFType, freeASumHomEquiv_symm_gen]
      have hi0 : i = ⟨0, by simp [hd]⟩ := Fin.ext (by have hi := i.2; simp [hd] at hi; omega)
      subst hi0
      have hcast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (h1 : a₁ ∈ L) (h2 : a₂ ∈ L),
          (freeAFType fun d => if d ∈ L then 1 else 0).castDeg h
            (freeAFTypeGen (fun d => if d ∈ L then 1 else 0) a₁ ⟨0, by simp [h1]⟩) =
            freeAFTypeGen (fun d => if d ∈ L then 1 else 0) a₂ ⟨0, by simp [h2]⟩ := by rintro _ _ rfl _ _; rfl
      exact hcast _ (List.get_mem L _) hd
    · exact Fin.elim0 (finCongr (by simp [hd]) i)

private lemma exact_conj_freeAFType {L₁ L₂ : List ℕ} {C : GradedAModule}
    (hL₁ : L₁.Nodup) (hL₂ : L₂.Nodup) (f : AHom (freeASum L₁) (freeASum L₂))
    (g : AHom (freeASum L₂) C) (t : ℕ)
    (hex : LinearMap.range (f.toFun t) = LinearMap.ker (g.toFun t)) :
    LinearMap.range (((freeASumToAFType L₂).comp (f.comp (freeAFTypeToASum L₁))).toFun t) =
      LinearMap.ker ((g.comp (freeAFTypeToASum L₂)).toFun t) := by
  have h1 := freeASum_freeAFType_inv L₁ hL₁; have h2 := freeASum_freeAFType_inv L₂ hL₂
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  change (∃ y, (freeASumToAFType L₂).toFun t (f.toFun t ((freeAFTypeToASum L₁).toFun t y)) = x) ↔
    g.toFun t ((freeAFTypeToASum L₂).toFun t x) = 0
  rw [← LinearMap.mem_ker, ← hex, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; refine ⟨(freeAFTypeToASum L₁).toFun t y, ?_⟩
    change _ = ((freeAFTypeToASum L₂).comp (freeASumToAFType L₂)).toFun t _; rw [h2.1]; rfl
  · rintro ⟨u, hu⟩; refine ⟨(freeASumToAFType L₁).toFun t u, ?_⟩
    have ha : (freeAFTypeToASum L₁).toFun t ((freeASumToAFType L₁).toFun t u) = u := by
      change ((freeAFTypeToASum L₁).comp (freeASumToAFType L₁)).toFun t u = u; rw [h1.1]; rfl
    rw [ha, hu]; change ((freeASumToAFType L₂).comp (freeAFTypeToASum L₂)).toFun t x = x; rw [h2.2]; rfl

/-- **Global finite-type free `𝒜`-resolution of `𝒜 ⊗_{𝒜(1)} ℰ(0)`.** -/
noncomputable def e0GlobalRes : GlobalFreeAResolution (induceA1ToA e0Module) where
  gens := e0Mult
  d0 := (induceA1ToA_map e0AugA1).comp (freeAFTypeToASum [0])
  d s := (freeASumToAFType (e0Gens s)).comp
    ((induceA1ToA_map (mkFreeHom (e0Gens (s + 1)) (e0Gens s) (e0Spec s))).comp (freeAFTypeToASum (e0Gens (s + 1))))
  d0_surj t y := by
    obtain ⟨u, hu⟩ := induceA1ToA_surjective e0AugA1 t (fun k _ => e0AugA1_surj k) t le_rfl y
    refine ⟨(freeASumToAFType [0]).toFun t u, ?_⟩
    change (induceA1ToA_map e0AugA1).toFun t (((freeAFTypeToASum [0]).comp (freeASumToAFType [0])).toFun t u) = y
    rw [(freeASum_freeAFType_inv [0] (by decide)).1]; exact hu
  exact_zero t := exact_conj_freeAFType (by decide) (by decide)
    (induceA1ToA_map (mkFreeHom [2, 3] [0] (e0Spec 0))) (induceA1ToA_map e0AugA1) t
    (induceA1ToA_exact (mkFreeHom [2, 3] [0] (e0Spec 0)) e0AugA1 t (fun k _ => e0AugA1_exact k) t le_rfl)
  exact_succ s t := by
    have hinv0 := freeASum_freeAFType_inv (e0Gens s) (e0Gens_nodup s)
    have hker : LinearMap.ker (((freeASumToAFType (e0Gens s)).comp
        (induceA1ToA_map (mkFreeHom (e0Gens (s + 1)) (e0Gens s) (e0Spec s)))).toFun t) =
        LinearMap.ker ((induceA1ToA_map (mkFreeHom (e0Gens (s + 1)) (e0Gens s) (e0Spec s))).toFun t) := by
      ext z; simp only [LinearMap.mem_ker]
      exact ⟨fun h => by
          have h' := congrArg ((freeAFTypeToASum (e0Gens s)).toFun t) h
          change ((freeAFTypeToASum (e0Gens s)).comp (freeASumToAFType (e0Gens s))).toFun t _ = _ at h'
          rw [hinv0.1, map_zero] at h'; exact h',
        fun h => by change (freeASumToAFType _).toFun t _ = 0; rw [h, map_zero]⟩
    exact exact_conj_freeAFType (e0Gens_nodup (s + 2)) (e0Gens_nodup (s + 1))
      (induceA1ToA_map (mkFreeHom (e0Gens (s + 2)) (e0Gens (s + 1)) (e0Spec (s + 1))))
      ((freeASumToAFType (e0Gens s)).comp (induceA1ToA_map (mkFreeHom (e0Gens (s + 1)) (e0Gens s) (e0Spec s)))) t
      (hker ▸ induceA1ToA_exact (mkFreeHom (e0Gens (s + 2)) (e0Gens (s + 1)) (e0Spec (s + 1)))
        (mkFreeHom (e0Gens (s + 1)) (e0Gens s) (e0Spec s)) t (fun k _ => e0Diff_exact s k) t le_rfl)

/-- Vanishing of `Ext_𝒜^{s,t}(𝒜 ⊗_{𝒜(1)} ℰ(0), 𝔽₂)` whenever `t ∉ e0Gens s`. -/
theorem e0GlobalRes_ext_subsingleton (s t : ℕ) (ht : t ∉ e0Gens s) :
    Subsingleton (globalResExt e0GlobalRes trivialAModule s t) := by
  have hm0 : e0Mult s t = 0 := by simp [e0Mult, ht]
  have hsub : Subsingleton (AHom (freeAFType (e0GlobalRes.gens s)) (suspendA t trivialAModule)) :=
    (freeAFTypeHomTrivEquiv (e0Mult s) t).toEquiv.subsingleton_congr.mpr
      ⟨fun _ _ => funext fun i => Fin.elim0 (finCongr hm0 i)⟩
  exact ⟨fun a b => Quotient.inductionOn₂' a b fun x y =>
    congrArg Submodule.Quotient.mk (Subtype.ext (@Subsingleton.elim _ hsub x.1 y.1))⟩

/-! ### Part 3: Truncated Bridge Between `globalResExt` and `MinimalA1Resolution.ext` -/

private lemma freeAFType_eq_on_le {g : ℕ → ℕ} {K : GradedAModule} {T : ℕ}
    {u v : AHom (freeAFType g) K}
    (hgen : ∀ d ≤ T, ∀ i : Fin (g d), u.toFun d (freeAFTypeGen g d i) = v.toFun d (freeAFTypeGen g d i)) :
    ∀ t ≤ T, u.toFun t = v.toFun t := fun t ht => LinearMap.ext fun x => by
  rw [freeAFType_decomp g t x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => by
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [u.map_castDeg, v.map_castDeg, u.map_actA, v.map_actA, hgen d.1 (by have := d.isLt; omega) i]

private noncomputable def GlobalFreeAResolution.toGenTrunc {M : GradedAModule}
    (P : GlobalFreeAResolution M) (S T : ℕ) : GenFreeARes M (· < S) (· ≤ T) where
  obj s := freeAFType (P.gens s)
  d0 := P.d0
  d := P.d
  d0_surj t _ := P.d0_surj t
  exact_zero _ t _ := P.exact_zero t
  exact_succ s _ t _ := P.exact_succ s t
  lift s Q K g p h := by
    classical
    let imgs : ∀ d, Fin (P.gens s d) → Q.carrier d := fun d i =>
      if hd : d ≤ T then (h d hd (freeAFTypeGen (P.gens s) d i)).choose else 0
    refine ⟨(freeAFTypeHomEquiv (P.gens s) Q).symm imgs, freeAFType_eq_on_le fun d hd i => ?_⟩
    change p.toFun d (((freeAFTypeHomEquiv (P.gens s) Q).symm imgs).toFun d (freeAFTypeGen (P.gens s) d i)) = _
    rw [freeAFTypeHomEquiv_symm_gen_aux]
    simp only [imgs, dif_pos hd]; exact (h d hd (freeAFTypeGen (P.gens s) d i)).choose_spec

/-- Canonical comparison isomorphism between `globalResExt P trivialAModule s t` and
`resExt Q trivialAModule s t` in the exact range `s < S, t ≤ T`. -/
noncomputable def globalResExt_equiv_resExt {M : GradedAModule} {S T : ℕ}
    (P : GlobalFreeAResolution M) (Q : FreeAResolution M S T) (s t : ℕ)
    (hs : s < S) (ht : t ≤ T) :
    globalResExt P trivialAModule s t ≃ₗ[ZMod 2] resExt Q trivialAModule s t := by
  let Pg : GenFreeARes M (· < S) (· ≤ T) := P.toGenTrunc S T
  let Qg : GenFreeARes M (· < S) (· ≤ T) := Q.toGen
  have hS : ∀ k, k + 1 < S → k < S := fun _ h => Nat.lt_of_succ_lt h
  have hN : ∀ k, ¬ k ≤ T → Subsingleton ((suspendA t trivialAModule).carrier k) := fun k hk =>
    ⟨fun _ _ => funext fun _ => funext fun v => absurd v.down (by omega)⟩
  have hpb_eq : ∀ {A B : GradedAModule} {u v : AHom A B}, (∀ k ≤ T, u.toFun k = v.toFun k) →
      homPullbackA (K := suspendA t trivialAModule) u = homPullbackA (K := suspendA t trivialAModule) v :=
    fun heq => LinearMap.ext fun φ => AHom.ext <| funext fun k => LinearMap.ext fun x =>
      if hk : k ≤ T then congrArg (φ.toFun k) (LinearMap.congr_fun (heq k hk) x)
      else @Subsingleton.elim _ (hN k hk) _ _
  let genBdry (R : GenFreeARes M (· < S) (· ≤ T)) (k : ℕ) :
      Submodule (ZMod 2) (AHom (R.obj k) (suspendA t trivialAModule)) :=
    match k with | 0 => ⊥ | k' + 1 => LinearMap.range (homPullbackA (K := suspendA t trivialAModule) (R.d k'))
  let genKer (R : GenFreeARes M (· < S) (· ≤ T)) (k : ℕ) :=
    LinearMap.ker (homPullbackA (K := suspendA t trivialAModule) (R.d k))
  let genH (R : GenFreeARes M (· < S) (· ≤ T)) := genKer R s ⧸ (genBdry R s).comap (genKer R s).subtype
  let mkExt (A B : GenFreeARes M (· < S) (· ≤ T)) (m : GenChainMap A B) : genH B →ₗ[ZMod 2] genH A := by
    let mapK : genKer B s →ₗ[ZMod 2] genKer A s :=
      { toFun := fun φ => ⟨φ.1.comp (m.f s), by
          rw [LinearMap.mem_ker]
          have hc := LinearMap.congr_fun (hpb_eq fun k hk => (m.comm_d s hs k hk).symm) φ.1
          change φ.1.comp ((m.f s).comp (A.d s)) = 0
          change φ.1.comp ((m.f s).comp (A.d s)) = φ.1.comp ((B.d s).comp (m.f (s + 1))) at hc
          rw [hc, show φ.1.comp ((B.d s).comp (m.f (s + 1))) = (φ.1.comp (B.d s)).comp (m.f (s + 1)) from by ext _ _; rfl,
            show φ.1.comp (B.d s) = 0 from φ.2]; ext _ _; rfl⟩
        map_add' := fun _ _ => Subtype.ext (by ext _ _; rfl)
        map_smul' := fun _ _ => Subtype.ext (by ext _ _; rfl) }
    refine Submodule.mapQ _ _ mapK ?_
    rintro ⟨φ, hφ⟩ hmem; cases s with
    | zero =>
      have h0 : φ = 0 := hmem
      change (mapK ⟨φ, hφ⟩).1 ∈ (⊥ : Submodule (ZMod 2) _)
      rw [Submodule.mem_bot]; change φ.comp (m.f 0) = 0; rw [h0]; ext _ _; rfl
    | succ s' =>
      rcases hmem with ⟨ψ, rfl⟩; refine ⟨ψ.comp (m.f s'), ?_⟩
      exact (LinearMap.congr_fun (hpb_eq (m.comm_d s' (hS s' hs))) ψ).symm
  have hhtpy : ∀ (A B : GenFreeARes M (· < S) (· ≤ T)) (m1 m2 : GenChainMap A B),
      GenChainHomotopy m1 m2 → mkExt A B m1 = mkExt A B m2 := fun A B m1 m2 H => by
    apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨φ, hφ⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    have hφ0 : φ.comp (B.d s) = 0 := hφ
    cases s with
    | zero =>
      have heq := LinearMap.congr_fun (hpb_eq (H.htpy_zero hs)) φ
      change φ.comp ((B.d 0).comp (H.h 0)) = φ.comp (m1.f 0 - m2.f 0) at heq
      rw [Submodule.mem_bot]; change φ.comp (m1.f 0) - φ.comp (m2.f 0) = 0
      rw [show φ.comp (m1.f 0) - φ.comp (m2.f 0) = φ.comp (m1.f 0 - m2.f 0) from by ext k x; exact (map_sub (φ.toFun k) _ _).symm,
        ← heq, show φ.comp ((B.d 0).comp (H.h 0)) = (φ.comp (B.d 0)).comp (H.h 0) from by ext _ _; rfl, hφ0]; ext _ _; rfl
    | succ s' =>
      have heq := LinearMap.congr_fun (hpb_eq (H.htpy_succ s' hs)) φ
      change φ.comp ((B.d (s' + 1)).comp (H.h (s' + 1)) + (H.h s').comp (A.d s')) = φ.comp (m1.f (s' + 1) - m2.f (s' + 1)) at heq
      refine ⟨φ.comp (H.h s'), ?_⟩
      change (φ.comp (H.h s')).comp (A.d s') = φ.comp (m1.f (s' + 1)) - φ.comp (m2.f (s' + 1))
      rw [show φ.comp (m1.f (s' + 1)) - φ.comp (m2.f (s' + 1)) = φ.comp (m1.f (s' + 1) - m2.f (s' + 1)) from by
            ext k x; exact (map_sub (φ.toFun k) _ _).symm, ← heq,
          show φ.comp ((B.d (s' + 1)).comp (H.h (s' + 1)) + (H.h s').comp (A.d s')) =
            (φ.comp (B.d (s' + 1))).comp (H.h (s' + 1)) + (φ.comp (H.h s')).comp (A.d s') from by
            ext k x; exact map_add (φ.toFun k) _ _, hφ0]
      ext k x; exact (zero_add _).symm
  let f := (exists_genChainMap hS Pg Qg).some
  let g := (exists_genChainMap hS Qg Pg).some
  let idP : GenChainMap Pg Pg := ⟨fun _ => AHom.id _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  let idQ : GenChainMap Qg Qg := ⟨fun _ => AHom.id _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  let gf : GenChainMap Pg Pg := ⟨fun k => (g.f k).comp (f.f k),
    fun k hk => LinearMap.ext fun x => (LinearMap.congr_fun (g.comm_d0 k hk) _).trans (LinearMap.congr_fun (f.comm_d0 k hk) x),
    fun k hks j hj => LinearMap.ext fun x => (LinearMap.congr_fun (g.comm_d k hks j hj) _).trans
      (congrArg ((g.f k).toFun j) (LinearMap.congr_fun (f.comm_d k hks j hj) x))⟩
  let fg : GenChainMap Qg Qg := ⟨fun k => (f.f k).comp (g.f k),
    fun k hk => LinearMap.ext fun x => (LinearMap.congr_fun (f.comm_d0 k hk) _).trans (LinearMap.congr_fun (g.comm_d0 k hk) x),
    fun k hks j hj => LinearMap.ext fun x => (LinearMap.congr_fun (f.comm_d k hks j hj) _).trans
      (congrArg ((f.f k).toFun j) (LinearMap.congr_fun (g.comm_d k hks j hj) x))⟩
  refine LinearEquiv.ofLinearMap (mkExt Qg Pg g) (mkExt Pg Qg f) ?_ ?_
  · calc (mkExt Qg Pg g).comp (mkExt Pg Qg f) = mkExt Qg Qg fg := by apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl
      _ = mkExt Qg Qg idQ := hhtpy Qg Qg fg idQ (exists_genChainHomotopy hS fg idQ).some
      _ = LinearMap.id := by apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl
  · calc (mkExt Pg Qg f).comp (mkExt Qg Pg g) = mkExt Pg Pg gf := by apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl
      _ = mkExt Pg Pg idP := hhtpy Pg Pg gf idP (exists_genChainHomotopy hS gf idP).some
      _ = LinearMap.id := by apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl

/-- Canonical isomorphism `globalResExt P trivialAModule s t ≃ₗ[ZMod 2] R.ext s t` for any
truncated minimal `𝒜(1)`-resolution `R : MinimalA1Resolution M S T` and global resolution `P`
of `𝒜 ⊗_{𝒜(1)} M` in range `s < S, t ≤ T`. -/
noncomputable def globalResExt_equiv_minimalA1Ext {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (P : GlobalFreeAResolution (induceA1ToA M))
    (s t : ℕ) (hs : s < S) (ht : t ≤ T) :
    globalResExt P trivialAModule s t ≃ₗ[ZMod 2] R.ext s t :=
  (globalResExt_equiv_resExt P (inducedResolution R) s t hs ht).trans (ext_changeOfRings_equiv R s t)

end SymmetryPhysics.Topology.GeometricBordism
