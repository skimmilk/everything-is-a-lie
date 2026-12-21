/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.Invariants.TuraevViroBase

/-!
# Concrete 3-Manifold Triangulations & Universal Turaev–Viro State-Sum Evaluations

Constructs explicit closed 3-manifold triangulations and proves universal closed-form Turaev–Viro
state-sum evaluations valid for every spherical fusion category `TVSixJData`:

1. **Three Distinct Triangulations of `S³` (`S3_twoTet`, `S3_fourTet`, `S3_fiveTet` = `∂Δ⁴`):**
   Linked directly by global Pachner 1–4 and Pachner 2–3 moves, all evaluating identically to
   `Z_TV(C; S³) = 1 / D²`.
2. **Minimal 2-Tetrahedron `S¹ × S²` (`S1xS2_twoTet`):** Proves `Z_TV(C; S¹ × S²) = 1`.
3. **Minimal 2-Tetrahedron `ℝℙ³ = L(2; 1)` (`RP3_twoTet`):**
   Proves `Z_TV(C; ℝℙ³) = D⁻⁴ ∑_{a,b,d} 1_{adm(a,b,d)} d_a d_b`.
4. **Lens Spaces `L(3; 1)` (`L3_1_threeTet`), `L(5; 1)` (`L5_1_twoTet`), & 3-Torus `T³` (`T3_sixTet`):**
   Provides the explicit 3-tetrahedron bipyramid triangulation of `L(3; 1)`, 2-tetrahedron
   triangulation of `L(5; 1)`, and 6-tetrahedron Kuhn triangulation of `T³`.
-/

namespace EverythingIsALie.TQFT.TuraevViro3D

open scoped BigOperators

/-- 2-tetrahedron triangulation of `S³` (`V = 4, E = 6, F = 4, T = 2`). -/
def S3_twoTet : Triangulation3D :=
  pachner14Before 4 (Fin 6) (Unit) 0 1 2 3 4 5 (fun () => ⟨0, 1, 2, 3, 4, 5⟩)

/-- 5-tetrahedron triangulation of `S³` as `∂Δ⁴` (`V = 5, E = 10, F = 10, T = 5`),
obtained from `S3_twoTet` by one Pachner 1–4 move. -/
def S3_fiveTet : Triangulation3D :=
  pachner14After 4 (Fin 6) (Unit) 0 1 2 3 4 5 (fun () => ⟨0, 1, 2, 3, 4, 5⟩)

/-- 4-tetrahedron triangulation of `S³` (`V = 5, E = 9, F = 8, T = 4`),
obtained from `∂Δ⁴` by one inverse Pachner 3–2 move removing edge `(2, 4)`. -/
def S3_fourTet : Triangulation3D :=
  pachner23Before 5 (Fin 9) (Fin 2) 4 1 7 8 3 0 6 2 5
    (fun i => match i with | 0 => ⟨0, 1, 2, 3, 4, 5⟩ | 1 => ⟨0, 5, 8, 6, 3, 7⟩)

/-- **Universal `S³` State-Sum Theorem (2-Tetrahedron Triangulation):** `Z_TV(C; S³) = 1 / D²`. -/
theorem tvStateSum_S3_twoTet {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I) :
    tvStateSum C S3_twoTet = C.D2⁻¹ := by
  unfold S3_twoTet pachner14Before; rw [tvStateSum_mk]
  let equiv6 : (Fin 6 → I) ≃ I × I × I × I × I × I :=
    { toFun := fun φ => (φ 0, φ 1, φ 2, φ 3, φ 4, φ 5)
      invFun := fun p i => match i with
        | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2.1 | 4 => p.2.2.2.2.1 | 5 => p.2.2.2.2.2
      left_inv := fun φ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  have hrew :
      (∑ col : Fin 6 → I, (∏ e : Fin 6, C.qdim (col e)) *
        (∏ t : Unit ⊕ Unit, tetWeight C col (match t with
          | Sum.inl () => ⟨0, 1, 2, 3, 4, 5⟩
          | Sum.inr r => (fun _ => ⟨0, 1, 2, 3, 4, 5⟩) r))) =
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, ∑ e : I, ∑ f : I,
        C.qdim a * C.qdim b * C.qdim c * C.qdim d * C.qdim e * C.qdim f *
          (C.sixJ a b c d e f * C.sixJ a b c d e f) := by
    rw [Fintype.sum_equiv equiv6 _ (fun p =>
        (C.qdim p.1 * C.qdim p.2.1 * C.qdim p.2.2.1 * C.qdim p.2.2.2.1 * C.qdim p.2.2.2.2.1 * C.qdim p.2.2.2.2.2) *
        (C.sixJ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 *
         C.sixJ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)) (fun φ => by
        simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fin.prod_univ_six, tetWeight, equiv6, Equiv.coe_fn_mk])]
    simp_rw [Fintype.sum_prod_type]
  trans (C.D2⁻¹ ^ 4 * ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, ∑ e : I, ∑ f : I,
        C.qdim a * C.qdim b * C.qdim c * C.qdim d * C.qdim e * C.qdim f *
          (C.sixJ a b c d e f * C.sixJ a b c d e f))
  · exact congrArg (C.D2⁻¹ ^ 4 * ·) (by
      rw [← hrew]
      refine Finset.sum_congr rfl fun col _ => congrArg _ (Finset.prod_congr rfl fun t _ => ?_)
      rcases t with ⟨⟩ | ⟨⟩ <;> rfl)
  have hf : ∀ a b c d e : I,
      ∑ f : I, C.qdim a * C.qdim b * C.qdim c * C.qdim d * C.qdim e * C.qdim f *
        (C.sixJ a b c d e f * C.sixJ a b c d e f) =
      C.qdim a * ((if C.adm a e b then (1 : ℝ) else 0) * C.qdim b) *
        (C.qdim d * ((if C.adm d e c then (1 : ℝ) else 0) * C.qdim c)) := fun a b c d e => by
    have hfac : ∑ f : I, C.qdim a * C.qdim b * C.qdim c * C.qdim d * C.qdim e * C.qdim f *
        (C.sixJ a b c d e f * C.sixJ a b c d e f) =
      C.qdim a * C.qdim b * C.qdim c * C.qdim d * C.qdim e *
        ∑ f : I, C.qdim f * C.sixJ a b c d e f * C.sixJ a b c d e f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hfac, C.sixJ_orthogonality a b c d e e, C.adm_symm_23 a e b, C.adm_cyc d e c]
    have he := C.qdim_ne_zero e
    by_cases h1 : C.adm a b e = true
    · by_cases h2 : C.adm e c d = true
      · simp only [h1, h2, and_self, ↓reduceIte, one_mul]; field_simp [he]
      · simp [h1, h2]
    · simp [h1]
  have hsum :
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, ∑ e : I, ∑ f : I,
        C.qdim a * C.qdim b * C.qdim c * C.qdim d * C.qdim e * C.qdim f *
          (C.sixJ a b c d e f * C.sixJ a b c d e f) = C.D2 ^ 3 := by
    simp_rw [hf]
    calc ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, ∑ e : I,
          C.qdim a * ((if C.adm a e b then (1 : ℝ) else 0) * C.qdim b) *
            (C.qdim d * ((if C.adm d e c then (1 : ℝ) else 0) * C.qdim c))
        = ∑ e : I, (∑ a : I, C.qdim a * ∑ b : I, (if C.adm a e b then (1 : ℝ) else 0) * C.qdim b) *
            (∑ d : I, C.qdim d * ∑ c : I, (if C.adm d e c then (1 : ℝ) else 0) * C.qdim c) := by
          have hpull : ∀ f : I → I → I → I → I → ℝ,
              ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ a, ∑ b, ∑ d, ∑ c, f a b c d e := fun f => by
            trans ∑ a, ∑ b, ∑ e, ∑ d, ∑ c, f a b c d e
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              trans ∑ d, ∑ e, ∑ c, f a b c d e
              · exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
              · exact Finset.sum_comm
            · trans ∑ a, ∑ e, ∑ b, ∑ d, ∑ c, f a b c d e
              · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
              · exact Finset.sum_comm
          rw [hpull]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ e : I, (∑ a : I, C.qdim a * (C.qdim a * C.qdim e)) *
            (∑ d : I, C.qdim d * (C.qdim d * C.qdim e)) := by simp_rw [← C.qdim_mul]
      _ = ∑ e : I, (C.D2 * C.qdim e) * (C.D2 * C.qdim e) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have hA : ∑ a : I, C.qdim a * (C.qdim a * C.qdim e) = C.D2 * C.qdim e := by
            unfold TVSixJData.D2; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
          rw [hA]
      _ = C.D2 ^ 3 := by
          have hB : ∑ e : I, (C.D2 * C.qdim e) * (C.D2 * C.qdim e) = C.D2 ^ 2 * C.D2 := by
            unfold TVSixJData.D2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
          rw [hB]; ring
  rw [hsum]; have hD := C.D2_ne_zero; field_simp [hD]

/-- **Universal `∂Δ⁴ ≅ S³` State-Sum Theorem (via Pachner 1–4 Move):** `Z_TV(C; ∂Δ⁴) = 1 / D²`. -/
theorem tvStateSum_S3_fiveTet {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I) :
    tvStateSum C S3_fiveTet = C.D2⁻¹ := by
  unfold S3_fiveTet
  rw [← tvStateSum_pachner_1_4 C 4 (Fin 6) (Unit) 0 1 2 3 4 5 (fun () => ⟨0, 1, 2, 3, 4, 5⟩)]
  exact tvStateSum_S3_twoTet C

/-- **Universal 4-Tetrahedron `S³` State-Sum Theorem (via Pachner 2–3 Move):**
`Z_TV(C; S3_fourTet) = Z_TV(C; S3_fiveTet) = 1 / D²`. -/
theorem tvStateSum_S3_fourTet {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I) :
    tvStateSum C S3_fourTet = C.D2⁻¹ := by
  have h23 := tvStateSum_pachner_2_3 C 5 (Fin 9) (Fin 2) 4 1 7 8 3 0 6 2 5
    (fun i => match i with | 0 => ⟨0, 1, 2, 3, 4, 5⟩ | 1 => ⟨0, 5, 8, 6, 3, 7⟩)
  change tvStateSum C S3_fourTet = _ at h23
  rw [h23, ← tvStateSum_S3_fiveTet C]
  unfold pachner23After S3_fiveTet pachner14After; rw [tvStateSum_mk, tvStateSum_mk]
  congr 1
  let eEquiv : Option (Fin 9) ≃ Fin 4 ⊕ Fin 6 :=
    { toFun
        | none => Sum.inl 2
        | some 0 => Sum.inr 0 | some 1 => Sum.inr 1 | some 2 => Sum.inr 2
        | some 3 => Sum.inr 3 | some 4 => Sum.inr 4 | some 5 => Sum.inr 5
        | some 6 => Sum.inl 0 | some 7 => Sum.inl 1 | some 8 => Sum.inl 3
      invFun
        | Sum.inl 0 => some 6 | Sum.inl 1 => some 7 | Sum.inl 2 => none | Sum.inl 3 => some 8
        | Sum.inr 0 => some 0 | Sum.inr 1 => some 1 | Sum.inr 2 => some 2
        | Sum.inr 3 => some 3 | Sum.inr 4 => some 4 | Sum.inr 5 => some 5
      left_inv := fun o => by rcases o with _ | i; rfl; fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | j; (fin_cases i <;> rfl); (fin_cases j <;> rfl) }
  let colEquiv : (Option (Fin 9) → I) ≃ (Fin 4 ⊕ Fin 6 → I) :=
    { toFun := fun φ s => φ (eEquiv.symm s)
      invFun := fun ψ o => ψ (eEquiv o)
      left_inv := fun φ => by funext o; simp
      right_inv := fun ψ => by funext s; simp }
  refine Fintype.sum_equiv colEquiv _ _ fun φ => ?_
  congr 1
  · exact Fintype.prod_equiv eEquiv _ _ fun o => by simp [colEquiv]
  · simp only [Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_four,
      Fintype.prod_unique, tetWeight, Tetrahedron3D.map, colEquiv, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, eEquiv]
    have h0 : C.sixJ (φ (some 4)) (φ (some 1)) (φ (some 7)) (φ (some 6)) (φ (some 0)) (φ none) =
        C.sixJ (φ (some 0)) (φ (some 1)) (φ none) (φ (some 6)) (φ (some 4)) (φ (some 7)) :=
      C.sixJ_swap12 _ _ _ _ _ _
    have h1 : C.sixJ (φ (some 4)) (φ none) (φ (some 8)) (φ (some 3)) (φ (some 6)) (φ (some 2)) =
        C.sixJ (φ (some 4)) (φ (some 2)) (φ (some 8)) (φ (some 6)) (φ (some 3)) (φ none) :=
      (C.sixJ_swap23 _ _ _ _ _ _).symm
    have h2 : C.sixJ (φ (some 1)) (φ (some 7)) (φ (some 8)) (φ (some 2)) (φ none) (φ (some 5)) =
        C.sixJ (φ (some 1)) (φ (some 2)) (φ (some 8)) (φ (some 7)) (φ (some 5)) (φ none) :=
      (C.sixJ_swap23 _ _ _ _ _ _).trans (C.sixJ_swap01 _ _ _ _ _ _)
    rw [h0, h1, h2]; ring

/-- Minimal 2-tetrahedron triangulation of `S¹ × S²` (`V = 1, E = 3, F = 4, T = 2`). -/
def S1xS2_twoTet : Triangulation3D where
  numVertices := 1
  E := Fin 3
  T := Fin 2
  tet _ := ⟨0, 1, 2, 1, 0, 0⟩

/-- **Universal `S¹ × S²` State-Sum Theorem:** `Z_TV(C; S¹ × S²) = 1` for every `TVSixJData`. -/
theorem tvStateSum_S1xS2_twoTet {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I) :
    tvStateSum C S1xS2_twoTet = 1 := by
  unfold S1xS2_twoTet; rw [tvStateSum_mk]
  let equiv3 : (Fin 3 → I) ≃ I × I × I :=
    { toFun := fun φ => (φ 0, φ 1, φ 2)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun φ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hrew :
      ∑ col : Fin 3 → I, (∏ e : Fin 3, C.qdim (col e)) *
        (∏ _ : Fin 2, tetWeight C col ⟨0, 1, 2, 1, 0, 0⟩) =
      ∑ x : I, ∑ y : I, ∑ z : I,
        C.qdim x * C.qdim y * C.qdim z * (C.sixJ x y z y x x * C.sixJ x y z y x x) := by
    rw [Fintype.sum_equiv equiv3 _ (fun p =>
        (C.qdim p.1 * C.qdim p.2.1 * C.qdim p.2.2) *
        (C.sixJ p.1 p.2.1 p.2.2 p.2.1 p.1 p.1 * C.sixJ p.1 p.2.1 p.2.2 p.2.1 p.1 p.1)) (fun φ => by
        simp only [Fin.prod_univ_three, Fin.prod_univ_two, tetWeight, equiv3, Equiv.coe_fn_mk])]
    simp_rw [Fintype.sum_prod_type]
  change C.D2⁻¹ ^ 1 * _ = 1
  rw [pow_one, hrew]
  have hz : ∀ x y : I,
      ∑ z : I, C.qdim x * C.qdim y * C.qdim z * (C.sixJ x y z y x x * C.sixJ x y z y x x) =
      (if C.adm x x y then (1 : ℝ) else 0) * C.qdim y := fun x y => by
    have hsym : ∀ z : I, C.sixJ x y z y x x = C.sixJ x y x y x z := fun z =>
      (C.sixJ_swap12 x y z y x x).symm
    simp_rw [hsym]
    have hfac : ∑ z : I, C.qdim x * C.qdim y * C.qdim z * (C.sixJ x y x y x z * C.sixJ x y x y x z) =
        C.qdim x * C.qdim y * ∑ z : I, C.qdim z * C.sixJ x y x y x z * C.sixJ x y x y x z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [hfac, C.sixJ_orthogonality x y x y x x, C.adm_symm_23 x y x]
    have hx := C.qdim_ne_zero x
    by_cases h : C.adm x x y = true
    · simp only [h, and_self, ↓reduceIte, one_mul]; field_simp [hx]
    · simp [h]
  simp_rw [hz, ← C.qdim_mul]
  have hD : ∑ x : I, C.qdim x * C.qdim x = C.D2 := by
    unfold TVSixJData.D2; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hD, inv_mul_cancel₀ C.D2_ne_zero]

/-- Minimal 2-tetrahedron triangulation of `ℝℙ³ = L(2; 1)` (`V = 2, E = 4, F = 4, T = 2`). -/
def RP3_twoTet : Triangulation3D where
  numVertices := 2
  E := Fin 4
  T := Fin 2
  tet _ := ⟨0, 3, 0, 2, 1, 1⟩

/-- **Universal `ℝℙ³` State-Sum Formula:** `Z_TV(C; ℝℙ³) = D⁻⁴ ∑_{a,b,d} 1_{adm(a,b,d)} d_a d_b`. -/
theorem tvStateSum_RP3_twoTet {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I) :
    tvStateSum C RP3_twoTet =
      C.D2⁻¹ ^ 2 * ∑ a : I, ∑ b : I, ∑ d : I,
        if C.adm a b d then C.qdim a * C.qdim b else 0 := by
  unfold RP3_twoTet; rw [tvStateSum_mk]
  congr 1
  let equiv4 : (Fin 4 → I) ≃ I × I × I × I :=
    { toFun := fun φ => (φ 0, φ 1, φ 2, φ 3)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
      left_inv := fun φ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hrew :
      ∑ col : Fin 4 → I, (∏ e : Fin 4, C.qdim (col e)) *
        (∏ _ : Fin 2, tetWeight C col ⟨0, 3, 0, 2, 1, 1⟩) =
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I,
        C.qdim a * C.qdim b * C.qdim c * C.qdim d *
          (C.sixJ a d a c b b * C.sixJ a d a c b b) := by
    rw [Fintype.sum_equiv equiv4 _ (fun p =>
        (C.qdim p.1 * C.qdim p.2.1 * C.qdim p.2.2.1 * C.qdim p.2.2.2) *
        (C.sixJ p.1 p.2.2.2 p.1 p.2.2.1 p.2.1 p.2.1 * C.sixJ p.1 p.2.2.2 p.1 p.2.2.1 p.2.1 p.2.1))
        (fun φ => by simp only [Fin.prod_univ_four, Fin.prod_univ_two, tetWeight, equiv4, Equiv.coe_fn_mk])]
    simp_rw [Fintype.sum_prod_type]
  rw [hrew]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hsym : ∀ c : I, C.sixJ a d a c b b = C.sixJ a b a b d c := fun c =>
    (C.sixJ_swap01 a d a c b b).symm
  simp_rw [hsym]
  have hfac : ∑ c : I, C.qdim a * C.qdim b * C.qdim c * C.qdim d *
      (C.sixJ a b a b d c * C.sixJ a b a b d c) =
      C.qdim a * C.qdim b * C.qdim d * ∑ c : I, C.qdim c * C.sixJ a b a b d c * C.sixJ a b a b d c := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [hfac, C.sixJ_orthogonality a b a b d d, C.adm_cyc d a b]
  have hd := C.qdim_ne_zero d
  by_cases h : C.adm a b d = true
  · simp only [h, and_self, ↓reduceIte]; field_simp [hd]
  · simp [h]

/-- 3-tetrahedron bipyramid triangulation of `L(3; 1)` (`V = 2, E = 5, F = 6, T = 3`). -/
def L3_1_threeTet : Triangulation3D where
  numVertices := 2
  E := Fin 5
  T := Fin 3
  tet
    | 0 => ⟨0, 4, 1, 3, 2, 2⟩
    | 1 => ⟨0, 2, 1, 4, 3, 3⟩
    | 2 => ⟨0, 3, 1, 2, 4, 4⟩

/-- Exact state-sum expansion on `L3_1_threeTet` for any `TVSixJData`. -/
theorem tvStateSum_L3_1_threeTet {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I) :
    tvStateSum C L3_1_threeTet =
      C.D2⁻¹ ^ 2 * ∑ a : I, ∑ b : I, ∑ c0 : I, ∑ c1 : I, ∑ c2 : I,
        C.qdim a * C.qdim b * C.qdim c0 * C.qdim c1 * C.qdim c2 *
          (C.sixJ a c2 b c1 c0 c0 * C.sixJ a c0 b c2 c1 c1 * C.sixJ a c1 b c0 c2 c2) := by
  unfold L3_1_threeTet; rw [tvStateSum_mk]; congr 1
  let e5 : (Fin 5 → I) ≃ I × I × I × I × I :=
    { toFun := fun φ => (φ 0, φ 1, φ 2, φ 3, φ 4)
      invFun := fun p i => match i with
        | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2.1 | 4 => p.2.2.2.2
      left_inv := fun φ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e5 _ (fun p =>
      (C.qdim p.1 * C.qdim p.2.1 * C.qdim p.2.2.1 * C.qdim p.2.2.2.1 * C.qdim p.2.2.2.2) *
      (C.sixJ p.1 p.2.2.2.2 p.2.1 p.2.2.2.1 p.2.2.1 p.2.2.1 *
       C.sixJ p.1 p.2.2.1 p.2.1 p.2.2.2.2 p.2.2.2.1 p.2.2.2.1 *
       C.sixJ p.1 p.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.2 p.2.2.2.2)) (fun φ => by
      simp only [Fin.prod_univ_five, Fin.prod_univ_three, tetWeight, e5, Equiv.coe_fn_mk])]
  simp_rw [Fintype.sum_prod_type]

/-- Minimal 2-tetrahedron triangulation of `L(5; 1)` (`V = 1, E = 3, F = 4, T = 2`). -/
def L5_1_twoTet : Triangulation3D where
  numVertices := 1
  E := Fin 3
  T := Fin 2
  tet
    | 0 => ⟨0, 1, 2, 1, 0, 0⟩
    | 1 => ⟨0, 2, 1, 2, 0, 0⟩

/-- Exact state-sum expansion on `L5_1_twoTet` for any `TVSixJData`. -/
theorem tvStateSum_L5_1_twoTet {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I) :
    tvStateSum C L5_1_twoTet =
      C.D2⁻¹ * ∑ x : I, ∑ y : I, ∑ z : I,
        C.qdim x * C.qdim y * C.qdim z * (C.sixJ x y z y x x * C.sixJ x z y z x x) := by
  unfold L5_1_twoTet; rw [tvStateSum_mk, pow_one]; congr 1
  let e3 : (Fin 3 → I) ≃ I × I × I :=
    { toFun := fun φ => (φ 0, φ 1, φ 2)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun φ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e3 _ (fun p =>
      (C.qdim p.1 * C.qdim p.2.1 * C.qdim p.2.2) *
      (C.sixJ p.1 p.2.1 p.2.2 p.2.1 p.1 p.1 * C.sixJ p.1 p.2.2 p.2.1 p.2.2 p.1 p.1)) (fun φ => by
      simp only [Fin.prod_univ_three, Fin.prod_univ_two, tetWeight, e3, Equiv.coe_fn_mk])]
  simp_rw [Fintype.sum_prod_type]

/-- Standard 6-tetrahedron Kuhn (Freudenthal) triangulation of the 3-torus `T³`
(`V = 1, E = 7, F = 12, T = 6`), with edges `(0:x, 1:y, 2:z, 3:xy, 4:yz, 5:xz, 6:xyz)`. -/
def T3_sixTet : Triangulation3D where
  numVertices := 1
  E := Fin 7
  T := Fin 6
  tet
    | 0 => ⟨0, 1, 2, 6, 3, 4⟩
    | 1 => ⟨0, 2, 1, 6, 5, 4⟩
    | 2 => ⟨1, 0, 2, 6, 3, 5⟩
    | 3 => ⟨1, 2, 0, 6, 4, 5⟩
    | 4 => ⟨2, 0, 1, 6, 5, 3⟩
    | 5 => ⟨2, 1, 0, 6, 4, 3⟩

/-- Exact state-sum expansion on `T3_sixTet` for any `TVSixJData`. -/
theorem tvStateSum_T3_sixTet {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I) :
    tvStateSum C T3_sixTet =
      C.D2⁻¹ * ∑ x : I, ∑ y : I, ∑ z : I, ∑ xy : I, ∑ yz : I, ∑ xz : I, ∑ xyz : I,
        C.qdim x * C.qdim y * C.qdim z * C.qdim xy * C.qdim yz * C.qdim xz * C.qdim xyz *
          (C.sixJ x y z xyz xy yz * C.sixJ x z y xyz xz yz *
           C.sixJ y x z xyz xy xz * C.sixJ y z x xyz yz xz *
           C.sixJ z x y xyz xz xy * C.sixJ z y x xyz yz xy) := by
  unfold T3_sixTet; rw [tvStateSum_mk, pow_one]; congr 1
  let e7 : (Fin 7 → I) ≃ I × I × I × I × I × I × I :=
    { toFun := fun φ => (φ 0, φ 1, φ 2, φ 3, φ 4, φ 5, φ 6)
      invFun := fun p i => match i with
        | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2.1
        | 4 => p.2.2.2.2.1 | 5 => p.2.2.2.2.2.1 | 6 => p.2.2.2.2.2.2
      left_inv := fun φ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e7 _ (fun p =>
      (C.qdim p.1 * C.qdim p.2.1 * C.qdim p.2.2.1 * C.qdim p.2.2.2.1 *
       C.qdim p.2.2.2.2.1 * C.qdim p.2.2.2.2.2.1 * C.qdim p.2.2.2.2.2.2) *
      (C.sixJ p.1 p.2.1 p.2.2.1 p.2.2.2.2.2.2 p.2.2.2.1 p.2.2.2.2.1 *
       C.sixJ p.1 p.2.2.1 p.2.1 p.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.2.2.1 *
       C.sixJ p.2.1 p.1 p.2.2.1 p.2.2.2.2.2.2 p.2.2.2.1 p.2.2.2.2.2.1 *
       C.sixJ p.2.1 p.2.2.1 p.1 p.2.2.2.2.2.2 p.2.2.2.2.1 p.2.2.2.2.2.1 *
       C.sixJ p.2.2.1 p.1 p.2.1 p.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.2.1 *
       C.sixJ p.2.2.1 p.2.1 p.1 p.2.2.2.2.2.2 p.2.2.2.2.1 p.2.2.2.1)) (fun φ => by
      simp only [Fin.prod_univ_seven, Fin.prod_univ_six, tetWeight, e7, Equiv.coe_fn_mk])]
  simp_rw [Fintype.sum_prod_type]

end EverythingIsALie.TQFT.TuraevViro3D
