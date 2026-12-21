/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# 3D Turaev–Viro State-Sum TQFTs, Tetrahedral `6j` Symbols, & Pachner Move Invariance

Establishes the general framework for non-Abelian 3D Turaev–Viro state-sum topological quantum
field theories built from spherical fusion categories with tetrahedrally symmetric `6j` symbols:

1. **Tetrahedral `6j` Data (`TVSixJData`) & Unitary `F`-Symbol Constructor:**
   Packages multiplicity-free self-dual fusion admissibility `adm`, positive quantum dimensions
   `qdim`, total dimension squared `D² = ∑ d_a²`, and `S₄`-symmetric tetrahedral `6j` symbols
   satisfying exact orthogonality and the Biedenharn–Elliott pentagon identity. Proves full
   24-element tetrahedral `S₄` invariance (`sixJ_perm_S4`) and constructs `TVSixJData` directly
   from real unitary `F`-symbols via `G(a,b,c,d,e,f) = F(a,b,c,d,e,f) / √(d_e d_f)`.
2. **Exact Pachner 1–4 Move Invariance (`tv_pachner_1_4_local`):**
   Derives the local 1–4 subdivision identity from Biedenharn–Elliott, `S₄` symmetry,
   orthogonality, quantum-dimension fusion, and `∑ d_a² = D²`.
3. **3-Manifold Triangulations, State Sum (`tvStateSum`), & Global Pachner Invariance:**
   Defines `Triangulation3D` and `tvStateSum`, proving exact global invariance under both local
   Pachner 2–3 (`tvStateSum_pachner_2_3`) and Pachner 1–4 (`tvStateSum_pachner_1_4`) moves on
   arbitrary finite triangulations.
-/

namespace EverythingIsALie.Gauge.TuraevViro3D

open scoped BigOperators

/-! ### 1. Spherical Fusion Category Tetrahedral `6j` Data (`TVSixJData`) -/

/-- Tetrahedral `6j` symbol data for a self-dual multiplicity-free spherical fusion category.
The 6 arguments `(a, b, c, d, e, f)` label the edges of a tetrahedron `{0, 1, 2, 3}` with
`a = (0,1)`, `b = (1,2)`, `c = (2,3)`, `d = (0,3)`, `e = (0,2)`, `f = (1,3)`, whose four
triangular faces are `(a, b, e)`, `(e, c, d)`, `(b, c, f)`, and `(a, f, d)`. -/
structure TVSixJData (I : Type*) [Fintype I] [DecidableEq I] where
  unit : I
  adm : I → I → I → Bool
  adm_symm_12 : ∀ a b c : I, adm a b c = adm b a c
  adm_symm_23 : ∀ a b c : I, adm a b c = adm a c b
  adm_unit_left : ∀ a b : I, adm unit a b = decide (a = b)
  qdim : I → ℝ
  qdim_pos : ∀ a : I, 0 < qdim a
  qdim_unit : qdim unit = 1
  qdim_mul : ∀ a b : I, qdim a * qdim b = ∑ c : I, (if adm a b c then (1 : ℝ) else 0) * qdim c
  sixJ : I → I → I → I → I → I → ℝ
  sixJ_eq_zero_of_not_adm : ∀ a b c d e f : I,
    (adm a b e && adm e c d && adm b c f && adm a f d) = false → sixJ a b c d e f = 0
  sixJ_swap01 : ∀ a b c d e f : I, sixJ a e c f b d = sixJ a b c d e f
  sixJ_swap12 : ∀ a b c d e f : I, sixJ e b f d a c = sixJ a b c d e f
  sixJ_swap23 : ∀ a b c d e f : I, sixJ a f c e d b = sixJ a b c d e f
  sixJ_orthogonality : ∀ a b c d e₁ e₂ : I,
    ∑ f : I, qdim f * sixJ a b c d e₁ f * sixJ a b c d e₂ f =
      if e₁ = e₂ ∧ adm a b e₁ = true ∧ adm e₁ c d = true then (qdim e₁)⁻¹ else 0
  sixJ_pentagon : ∀ a b c d e f g k l : I,
    sixJ f c d e g l * sixJ a b l e f k =
      ∑ h : I, qdim h * sixJ a b c g f h * sixJ a h d e g k * sixJ b c d k h l

namespace TVSixJData

/-- Edge label lookup on `Fin 4` vertices for `(a, b, c, d, e, f)`. -/
def tetEdge {I : Type*} (a b c d e f : I) : Fin 4 → Fin 4 → I
  | 0, 1 | 1, 0 => a
  | 1, 2 | 2, 1 => b
  | 2, 3 | 3, 2 => c
  | 0, 3 | 3, 0 => d
  | 0, 2 | 2, 0 => e
  | 1, 3 | 3, 1 => f
  | _, _ => a

private lemma tetEdge_symm {I : Type*} (a b c d e f : I) (i j : Fin 4) :
    tetEdge a b c d e f i j = tetEdge a b c d e f j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma tetEdge_comp {I : Type*} (σ : Equiv.Perm (Fin 4)) (a b c d e f : I)
    (i j : Fin 4) (hij : i ≠ j) :
    let L := tetEdge a b c d e f
    tetEdge (L (σ 0) (σ 1)) (L (σ 1) (σ 2)) (L (σ 2) (σ 3))
            (L (σ 0) (σ 3)) (L (σ 0) (σ 2)) (L (σ 1) (σ 3)) i j = L (σ i) (σ j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl | exact tetEdge_symm a b c d e f _ _

variable {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I)

/-- Total squared quantum dimension `D² = ∑_a d_a²`. -/
noncomputable def D2 : ℝ := ∑ a : I, C.qdim a ^ 2

/-- Admissibility of all four faces of a tetrahedron `(a, b, c, d, e, f)`. -/
def tetAdm (a b c d e f : I) : Bool :=
  C.adm a b e && C.adm e c d && C.adm b c f && C.adm a f d

lemma qdim_ne_zero (a : I) : C.qdim a ≠ 0 := (C.qdim_pos a).ne'

lemma D2_pos : 0 < C.D2 := by
  unfold D2
  have h1 : (0 : ℝ) < C.qdim C.unit ^ 2 := by rw [C.qdim_unit]; norm_num
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun a _ => sq_nonneg (C.qdim a)) (Finset.mem_univ C.unit))

lemma D2_ne_zero : C.D2 ≠ 0 := C.D2_pos.ne'

lemma adm_symm_13 (a b c : I) : C.adm a b c = C.adm c b a := by
  rw [C.adm_symm_12, C.adm_symm_23, C.adm_symm_12]

lemma adm_cyc (a b c : I) : C.adm a b c = C.adm b c a := by
  rw [C.adm_symm_12, C.adm_symm_23]

/-- Evaluation of `sixJ` on the `σ`-permuted tetrahedron for any `σ ∈ S₄`. -/
noncomputable def sixJPerm (σ : Equiv.Perm (Fin 4)) (a b c d e f : I) : ℝ :=
  let L := tetEdge a b c d e f
  C.sixJ (L (σ 0) (σ 1)) (L (σ 1) (σ 2)) (L (σ 2) (σ 3))
         (L (σ 0) (σ 3)) (L (σ 0) (σ 2)) (L (σ 1) (σ 3))

private lemma sixJPerm_mul (σ τ : Equiv.Perm (Fin 4)) (a b c d e f : I) :
    C.sixJPerm (σ * τ) a b c d e f =
      let L := tetEdge a b c d e f
      C.sixJPerm τ (L (σ 0) (σ 1)) (L (σ 1) (σ 2)) (L (σ 2) (σ 3))
                   (L (σ 0) (σ 3)) (L (σ 0) (σ 2)) (L (σ 1) (σ 3)) := by
  simp only [sixJPerm, Equiv.Perm.mul_apply]
  congr 1 <;> exact (tetEdge_comp σ a b c d e f _ _ (τ.injective.ne (by decide))).symm

private lemma sixJPerm_swap01 (a b c d e f : I) :
    C.sixJPerm (Equiv.swap 0 1) a b c d e f = C.sixJ a b c d e f := by
  simpa [sixJPerm, tetEdge, Equiv.swap_apply_def] using C.sixJ_swap01 a b c d e f

private lemma sixJPerm_swap12 (a b c d e f : I) :
    C.sixJPerm (Equiv.swap 1 2) a b c d e f = C.sixJ a b c d e f := by
  simpa [sixJPerm, tetEdge, Equiv.swap_apply_def] using C.sixJ_swap12 a b c d e f

private lemma sixJPerm_swap23 (a b c d e f : I) :
    C.sixJPerm (Equiv.swap 2 3) a b c d e f = C.sixJ a b c d e f := by
  simpa [sixJPerm, tetEdge, Equiv.swap_apply_def] using C.sixJ_swap23 a b c d e f

/-- **Full 24-Element Tetrahedral `S₄` Symmetry:** `sixJ` is invariant under every permutation
`σ ∈ S₄` of the four vertices of the tetrahedron. -/
theorem sixJ_perm_S4 (σ : Equiv.Perm (Fin 4)) (a b c d e f : I) :
    C.sixJPerm σ a b c d e f = C.sixJ a b c d e f := by
  have hmul : ∀ σ₁ σ₂ : Equiv.Perm (Fin 4),
      (∀ x₁ x₂ x₃ x₄ x₅ x₆, C.sixJPerm σ₁ x₁ x₂ x₃ x₄ x₅ x₆ = C.sixJ x₁ x₂ x₃ x₄ x₅ x₆) →
      (∀ x₁ x₂ x₃ x₄ x₅ x₆, C.sixJPerm σ₂ x₁ x₂ x₃ x₄ x₅ x₆ = C.sixJ x₁ x₂ x₃ x₄ x₅ x₆) →
      ∀ x₁ x₂ x₃ x₄ x₅ x₆, C.sixJPerm (σ₁ * σ₂) x₁ x₂ x₃ x₄ x₅ x₆ = C.sixJ x₁ x₂ x₃ x₄ x₅ x₆ := by
    intro σ₁ σ₂ h1 h2 x₁ x₂ x₃ x₄ x₅ x₆; rw [C.sixJPerm_mul, h2, ← sixJPerm, h1]
  have h01 := C.sixJPerm_swap01; have h12 := C.sixJPerm_swap12; have h23 := C.sixJPerm_swap23
  have h02 : ∀ x₁ x₂ x₃ x₄ x₅ x₆, C.sixJPerm (Equiv.swap 0 2) x₁ x₂ x₃ x₄ x₅ x₆ = C.sixJ x₁ x₂ x₃ x₄ x₅ x₆ := by
    rw [show Equiv.swap (0 : Fin 4) 2 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 by decide]
    exact hmul _ _ (hmul _ _ h01 h12) h01
  have h13 : ∀ x₁ x₂ x₃ x₄ x₅ x₆, C.sixJPerm (Equiv.swap 1 3) x₁ x₂ x₃ x₄ x₅ x₆ = C.sixJ x₁ x₂ x₃ x₄ x₅ x₆ := by
    rw [show Equiv.swap (1 : Fin 4) 3 = Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 by decide]
    exact hmul _ _ (hmul _ _ h12 h23) h12
  have h03 : ∀ x₁ x₂ x₃ x₄ x₅ x₆, C.sixJPerm (Equiv.swap 0 3) x₁ x₂ x₃ x₄ x₅ x₆ = C.sixJ x₁ x₂ x₃ x₄ x₅ x₆ := by
    rw [show Equiv.swap (0 : Fin 4) 3 = Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 0 1 by decide]
    exact hmul _ _ (hmul _ _ h01 h13) h01
  have hswap : ∀ i j : Fin 4, ∀ x₁ x₂ x₃ x₄ x₅ x₆,
      C.sixJPerm (Equiv.swap i j) x₁ x₂ x₃ x₄ x₅ x₆ = C.sixJ x₁ x₂ x₃ x₄ x₅ x₆ := by
    intro i j x₁ x₂ x₃ x₄ x₅ x₆
    fin_cases i <;> fin_cases j
    all_goals first
      | (simp [sixJPerm, tetEdge]; done)
      | exact h01 _ _ _ _ _ _ | exact h12 _ _ _ _ _ _ | exact h23 _ _ _ _ _ _
      | exact h02 _ _ _ _ _ _ | exact h13 _ _ _ _ _ _ | exact h03 _ _ _ _ _ _
  revert a b c d e f
  refine Equiv.Perm.swap_induction_on σ (fun _ _ _ _ _ _ => rfl) fun π i j _ ih =>
    hmul (Equiv.swap i j) π (hswap i j) ih

/-- General constructor building `TVSixJData` from real unitary `F`-symbols via
`sixJ(a, b, c, d, e, f) = F(a, b, c, d, e, f) / √(d_e d_f)`. Automatically proves exact
orthogonality and the Biedenharn–Elliott pentagon identity. -/
noncomputable def ofUnitaryF
    (unit : I) (adm : I → I → I → Bool)
    (adm_symm_12 : ∀ a b c : I, adm a b c = adm b a c)
    (adm_symm_23 : ∀ a b c : I, adm a b c = adm a c b)
    (adm_unit_left : ∀ a b : I, adm unit a b = decide (a = b))
    (qdim : I → ℝ) (qdim_pos : ∀ a : I, 0 < qdim a) (qdim_unit : qdim unit = 1)
    (qdim_mul : ∀ a b : I, qdim a * qdim b = ∑ c : I, (if adm a b c then (1 : ℝ) else 0) * qdim c)
    (F : I → I → I → I → I → I → ℝ)
    (F_zero : ∀ a b c d e f : I,
      (adm a b e && adm e c d && adm b c f && adm a f d) = false → F a b c d e f = 0)
    (F_orth : ∀ a b c d e₁ e₂ : I,
      ∑ f : I, F a b c d e₁ f * F a b c d e₂ f =
        if e₁ = e₂ ∧ adm a b e₁ = true ∧ adm e₁ c d = true then 1 else 0)
    (F_pent : ∀ a b c d e f g k l : I,
      F f c d e g l * F a b l e f k =
        ∑ h : I, F a b c g f h * F a h d e g k * F b c d k h l)
    (G_swap01 : ∀ a b c d e f : I,
      F a e c f b d / Real.sqrt (qdim b * qdim d) = F a b c d e f / Real.sqrt (qdim e * qdim f))
    (G_swap12 : ∀ a b c d e f : I,
      F e b f d a c / Real.sqrt (qdim a * qdim c) = F a b c d e f / Real.sqrt (qdim e * qdim f))
    (G_swap23 : ∀ a b c d e f : I,
      F a f c e d b / Real.sqrt (qdim d * qdim b) = F a b c d e f / Real.sqrt (qdim e * qdim f)) :
    TVSixJData I where
  unit := unit; adm := adm; adm_symm_12 := adm_symm_12; adm_symm_23 := adm_symm_23
  adm_unit_left := adm_unit_left; qdim := qdim; qdim_pos := qdim_pos; qdim_unit := qdim_unit
  qdim_mul := qdim_mul
  sixJ := fun a b c d e f => F a b c d e f / Real.sqrt (qdim e * qdim f)
  sixJ_eq_zero_of_not_adm := fun a b c d e f h => by rw [F_zero a b c d e f h, zero_div]
  sixJ_swap01 := G_swap01; sixJ_swap12 := G_swap12; sixJ_swap23 := G_swap23
  sixJ_orthogonality := fun a b c d e₁ e₂ => by
    have hsq : ∀ x : I, Real.sqrt (qdim x) ≠ 0 := fun x => (Real.sqrt_pos.mpr (qdim_pos x)).ne'
    have hterm : ∀ f : I,
        qdim f * (F a b c d e₁ f / Real.sqrt (qdim e₁ * qdim f)) *
          (F a b c d e₂ f / Real.sqrt (qdim e₂ * qdim f)) =
        (Real.sqrt (qdim e₁) * Real.sqrt (qdim e₂))⁻¹ * (F a b c d e₁ f * F a b c d e₂ f) := fun f => by
      rw [Real.sqrt_mul (qdim_pos e₁).le, Real.sqrt_mul (qdim_pos e₂).le]
      have hf := Real.sq_sqrt (qdim_pos f).le
      field_simp [hsq e₁, hsq e₂, hsq f]; rw [hf]; ring
    simp_rw [hterm, ← Finset.mul_sum, F_orth]
    split_ifs with h
    · rcases h with ⟨rfl, _, _⟩; rw [mul_one, ← sq, Real.sq_sqrt (qdim_pos e₁).le]
    · rw [mul_zero]
  sixJ_pentagon := fun a b c d e f g k l => by
    have hsq : ∀ x : I, Real.sqrt (qdim x) ≠ 0 := fun x => (Real.sqrt_pos.mpr (qdim_pos x)).ne'
    have hlhs : (F f c d e g l / Real.sqrt (qdim g * qdim l)) *
        (F a b l e f k / Real.sqrt (qdim f * qdim k)) =
        (Real.sqrt (qdim g) * Real.sqrt (qdim l) * Real.sqrt (qdim f) * Real.sqrt (qdim k))⁻¹ *
        (F f c d e g l * F a b l e f k) := by
      rw [Real.sqrt_mul (qdim_pos g).le, Real.sqrt_mul (qdim_pos f).le]
      field_simp [hsq g, hsq l, hsq f, hsq k]
    have hrhs : ∀ h : I,
        qdim h * (F a b c g f h / Real.sqrt (qdim f * qdim h)) *
          (F a h d e g k / Real.sqrt (qdim g * qdim k)) *
          (F b c d k h l / Real.sqrt (qdim h * qdim l)) =
        (Real.sqrt (qdim g) * Real.sqrt (qdim l) * Real.sqrt (qdim f) * Real.sqrt (qdim k))⁻¹ *
          (F a b c g f h * F a h d e g k * F b c d k h l) := fun h => by
      rw [Real.sqrt_mul (qdim_pos f).le, Real.sqrt_mul (qdim_pos g).le, Real.sqrt_mul (qdim_pos h).le]
      have hhq := Real.sq_sqrt (qdim_pos h).le
      field_simp [hsq f, hsq g, hsq h, hsq k, hsq l]; rw [hhq]; ring
    rw [hlhs]; simp_rw [hrhs, ← Finset.mul_sum, F_pent]

/-! ### 2. General Local Pachner 1–4 Move Invariance Theorem -/

/-- **General Local Pachner 1–4 Move Invariance:** Subdividing a single tetrahedron `(a,b,c,d,e,f)`
by placing an interior vertex (contributing `D⁻²`) connected to the four boundary vertices by four
interior edges `(w, x, y, z)` reproduces `sixJ(a, b, c, d, e, f)` identically for any `TVSixJData`. -/
theorem tv_pachner_1_4_local (a b c d e f : I) :
    C.D2⁻¹ * ∑ w : I, ∑ x : I, ∑ y : I, ∑ z : I,
      C.qdim w * C.qdim x * C.qdim y * C.qdim z *
        C.sixJ a b y w e x * C.sixJ e c z w d y * C.sixJ b c z x f y * C.sixJ a f z w d x =
      C.sixJ a b c d e f := by
  have hstep_y : ∀ w x z : I,
      ∑ y : I, C.qdim y * C.sixJ a b y w e x * C.sixJ e c z w d y * C.sixJ b c z x f y =
        C.sixJ a f z w d x * C.sixJ a b c d e f := fun w x z => by
    have hpent := C.sixJ_pentagon e b x z d a w c f
    have hL1 : C.sixJ a x z d w f = C.sixJ a f z w d x := (C.sixJ_swap23 a x z d w f).symm
    have hL2 : C.sixJ e b f d a c = C.sixJ a b c d e f := C.sixJ_swap12 a b c d e f
    have hR1 : ∀ y : I, C.sixJ e b x w a y = C.sixJ a b y w e x := fun y => C.sixJ_swap12 a b y w e x
    have hR2 : ∀ y : I, C.sixJ e y z d w c = C.sixJ e c z w d y := fun y => (C.sixJ_swap23 e y z d w c).symm
    have hR3 : ∀ y : I, C.sixJ b x z c y f = C.sixJ b c z x f y := fun y =>
      (C.sixJ_swap23 b f z y c x).trans (C.sixJ_swap01 b c z x f y)
    rw [← hL1, ← hL2, hpent]
    exact Finset.sum_congr rfl fun y _ => by rw [hR1 y, hR2 y, hR3 y]
  have hcollapse :
      ∑ w : I, ∑ x : I, ∑ y : I, ∑ z : I,
        C.qdim w * C.qdim x * C.qdim y * C.qdim z *
          C.sixJ a b y w e x * C.sixJ e c z w d y * C.sixJ b c z x f y * C.sixJ a f z w d x =
      (∑ w : I, ∑ z : I, ∑ x : I,
        C.qdim w * C.qdim z * (C.qdim x * C.sixJ a f z w d x * C.sixJ a f z w d x)) *
      C.sixJ a b c d e f := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hxz : ∑ x : I, ∑ y : I, ∑ z : I,
        C.qdim w * C.qdim x * C.qdim y * C.qdim z *
          C.sixJ a b y w e x * C.sixJ e c z w d y * C.sixJ b c z x f y * C.sixJ a f z w d x =
      ∑ x : I, ∑ z : I,
        C.qdim w * C.qdim x * C.qdim z * C.sixJ a f z w d x *
          (∑ y : I, C.qdim y * C.sixJ a b y w e x * C.sixJ e c z w d y * C.sixJ b c z x f y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hxz, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hstep_y w x z]; ring
  rw [hcollapse]
  by_cases hadm : C.adm a f d = true
  · have hinner :
        ∑ w : I, ∑ z : I, ∑ x : I,
          C.qdim w * C.qdim z * (C.qdim x * C.sixJ a f z w d x * C.sixJ a f z w d x) = C.D2 := by
      have h1 : ∀ w z : I,
          ∑ x : I, C.qdim w * C.qdim z * (C.qdim x * C.sixJ a f z w d x * C.sixJ a f z w d x) =
            C.qdim w * (C.qdim d)⁻¹ * ((if C.adm d w z then (1 : ℝ) else 0) * C.qdim z) := fun w z => by
        rw [← Finset.mul_sum, C.sixJ_orthogonality a f z w d d, C.adm_symm_23 d w z]
        simp only [hadm, true_and]; split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum, ← C.qdim_mul d]
      unfold D2
      exact Finset.sum_congr rfl fun w _ => by have hd := C.qdim_ne_zero d; field_simp [hd]
    rw [hinner, ← mul_assoc, inv_mul_cancel₀ C.D2_ne_zero, one_mul]
  · have hzero : C.sixJ a b c d e f = 0 :=
      C.sixJ_eq_zero_of_not_adm a b c d e f (by simp [Bool.eq_false_iff.mpr hadm])
    rw [hzero, mul_zero, mul_zero]

end TVSixJData

/-! ### 3. 3-Manifold Triangulations, State Sum, and Global Pachner Move Invariance -/

/-- A single 3-simplex (tetrahedron) inside a triangulation with edge set `E`. -/
structure Tetrahedron3D (E : Type*) where
  a : E
  b : E
  c : E
  d : E
  e : E
  f : E

/-- A finite closed 3-manifold triangulation with `numVertices` vertices, finite edge set `E`,
and finite tetrahedron set `T`. -/
structure Triangulation3D where
  numVertices : ℕ
  E : Type
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  T : Type
  [fintypeT : Fintype T]
  tet : T → Tetrahedron3D E

attribute [instance] Triangulation3D.fintypeE Triangulation3D.decEqE Triangulation3D.fintypeT

/-- Weight of a single tetrahedron under an edge coloring `col : E → I`. -/
noncomputable def tetWeight {I E : Type*} [Fintype I] [DecidableEq I]
    (C : TVSixJData I) (col : E → I) (t : Tetrahedron3D E) : ℝ :=
  C.sixJ (col t.a) (col t.b) (col t.c) (col t.d) (col t.e) (col t.f)

/-- **3D Turaev–Viro State Sum** on a finite triangulation `M`:
`Z_TV(C; M) = (D²)^{-|V|} ∑_{col : E → I} (∏_{e ∈ E} d_{col(e)}) (∏_{t ∈ T} 6j(col(t)))`. -/
noncomputable def tvStateSum {I : Type*} [Fintype I] [DecidableEq I]
    (C : TVSixJData I) (M : Triangulation3D) : ℝ :=
  C.D2⁻¹ ^ M.numVertices *
    ∑ col : M.E → I, (∏ e : M.E, C.qdim (col e)) * (∏ t : M.T, tetWeight C col (M.tet t))

lemma tvStateSum_mk {I : Type*} [Fintype I] [DecidableEq I] (C : TVSixJData I)
    (V : ℕ) (E : Type) [Fintype E] [DecidableEq E] (T : Type) [Fintype T]
    (tet : T → Tetrahedron3D E) :
    tvStateSum C ⟨V, E, T, tet⟩ =
      C.D2⁻¹ ^ V * ∑ col : E → I, (∏ e : E, C.qdim (col e)) * (∏ t : T, tetWeight C col (tet t)) :=
  rfl

/-- Lift a tetrahedron along an edge inclusion `ι : E → E'`. -/
def Tetrahedron3D.map {E E' : Type*} (ι : E → E') (t : Tetrahedron3D E) : Tetrahedron3D E' :=
  ⟨ι t.a, ι t.b, ι t.c, ι t.d, ι t.e, ι t.f⟩

/-- Ambient triangulation before a local Pachner 2–3 move on boundary edges `(a,b,c,d,e,f,g,k,l)`. -/
def pachner23Before (V : ℕ) (E R : Type) [Fintype E] [DecidableEq E] [Fintype R]
    (a b c d e f g k l : E) (rest : R → Tetrahedron3D E) : Triangulation3D where
  numVertices := V
  E := E
  T := Fin 2 ⊕ R
  tet
    | Sum.inl 0 => ⟨f, c, d, e, g, l⟩
    | Sum.inl 1 => ⟨a, b, l, e, f, k⟩
    | Sum.inr r => rest r

/-- Ambient triangulation after a local Pachner 2–3 move adding interior edge `none : Option E`. -/
def pachner23After (V : ℕ) (E R : Type) [Fintype E] [DecidableEq E] [Fintype R]
    (a b c d e f g k l : E) (rest : R → Tetrahedron3D E) : Triangulation3D where
  numVertices := V
  E := Option E
  T := Fin 3 ⊕ R
  tet
    | Sum.inl 0 => ⟨some a, some b, some c, some g, some f, none⟩
    | Sum.inl 1 => ⟨some a, none, some d, some e, some g, some k⟩
    | Sum.inl 2 => ⟨some b, some c, some d, some k, none, some l⟩
    | Sum.inr r => (rest r).map some

/-- **Global Pachner 2–3 Move Invariance:** Replacing two tetrahedra sharing an interior face by
three tetrahedra sharing an interior edge leaves `tvStateSum` invariant on any triangulation. -/
theorem tvStateSum_pachner_2_3 {I : Type*} [Fintype I] [DecidableEq I]
    (C : TVSixJData I) (V : ℕ) (E R : Type) [Fintype E] [DecidableEq E] [Fintype R]
    (a b c d e f g k l : E) (rest : R → Tetrahedron3D E) :
    tvStateSum C (pachner23Before V E R a b c d e f g k l rest) =
      tvStateSum C (pachner23After V E R a b c d e f g k l rest) := by
  unfold pachner23Before pachner23After
  rw [tvStateSum_mk, tvStateSum_mk]
  congr 1
  let equivCol : (Option E → I) ≃ (E → I) × I :=
    { toFun := fun φ => (fun x => φ (some x), φ none)
      invFun := fun p o => match o with | none => p.2 | some x => p.1 x
      left_inv := fun φ => by funext o; cases o <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hR :
      ∑ col : Option E → I,
        (∏ x : Option E, C.qdim (col x)) *
          ∏ t : Fin 3 ⊕ R, tetWeight C col (match t with
            | Sum.inl 0 => ⟨some a, some b, some c, some g, some f, none⟩
            | Sum.inl 1 => ⟨some a, none, some d, some e, some g, some k⟩
            | Sum.inl 2 => ⟨some b, some c, some d, some k, none, some l⟩
            | Sum.inr r => (rest r).map some) =
      ∑ p : (E → I) × I,
        (C.qdim p.2 * ∏ x : E, C.qdim (p.1 x)) *
          ((C.sixJ (p.1 a) (p.1 b) (p.1 c) (p.1 g) (p.1 f) p.2 *
            C.sixJ (p.1 a) p.2 (p.1 d) (p.1 e) (p.1 g) (p.1 k) *
            C.sixJ (p.1 b) (p.1 c) (p.1 d) (p.1 k) p.2 (p.1 l)) *
            ∏ r : R, tetWeight C p.1 (rest r)) :=
    Fintype.sum_equiv equivCol _ _ fun φ => by
      rw [Fintype.prod_option, Fintype.prod_sum_type, Fin.prod_univ_three]
      simp only [tetWeight, Tetrahedron3D.map, equivCol, Equiv.coe_fn_mk]
  rw [hR, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [tetWeight]
  rw [C.sixJ_pentagon (col a) (col b) (col c) (col d) (col e) (col f) (col g) (col k) (col l),
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- Ambient triangulation before a local Pachner 1–4 move on a tetrahedron `(a,b,c,d,e,f)`. -/
def pachner14Before (V : ℕ) (E R : Type) [Fintype E] [DecidableEq E] [Fintype R]
    (a b c d e f : E) (rest : R → Tetrahedron3D E) : Triangulation3D where
  numVertices := V
  E := E
  T := Unit ⊕ R
  tet
    | Sum.inl () => ⟨a, b, c, d, e, f⟩
    | Sum.inr r => rest r

/-- Ambient triangulation after a local Pachner 1–4 move adding 1 vertex and 4 interior edges. -/
def pachner14After (V : ℕ) (E R : Type) [Fintype E] [DecidableEq E] [Fintype R]
    (a b c d e f : E) (rest : R → Tetrahedron3D E) : Triangulation3D where
  numVertices := V + 1
  E := Fin 4 ⊕ E
  T := Fin 4 ⊕ R
  tet
    | Sum.inl 0 => ⟨Sum.inr a, Sum.inr b, Sum.inl 2, Sum.inl 0, Sum.inr e, Sum.inl 1⟩
    | Sum.inl 1 => ⟨Sum.inr e, Sum.inr c, Sum.inl 3, Sum.inl 0, Sum.inr d, Sum.inl 2⟩
    | Sum.inl 2 => ⟨Sum.inr b, Sum.inr c, Sum.inl 3, Sum.inl 1, Sum.inr f, Sum.inl 2⟩
    | Sum.inl 3 => ⟨Sum.inr a, Sum.inr f, Sum.inl 3, Sum.inl 0, Sum.inr d, Sum.inl 1⟩
    | Sum.inr r => (rest r).map Sum.inr

/-- **Global Pachner 1–4 Move Invariance:** Subdividing any tetrahedron of a triangulation into
four tetrahedra by inserting an interior vertex leaves `tvStateSum` strictly invariant. -/
theorem tvStateSum_pachner_1_4 {I : Type*} [Fintype I] [DecidableEq I]
    (C : TVSixJData I) (V : ℕ) (E R : Type) [Fintype E] [DecidableEq E] [Fintype R]
    (a b c d e f : E) (rest : R → Tetrahedron3D E) :
    tvStateSum C (pachner14Before V E R a b c d e f rest) =
      tvStateSum C (pachner14After V E R a b c d e f rest) := by
  unfold pachner14Before pachner14After
  rw [tvStateSum_mk, tvStateSum_mk, pow_succ, mul_assoc]
  congr 1
  let equivCol : (Fin 4 ⊕ E → I) ≃ (E → I) × (I × I × I × I) :=
    { toFun := fun φ => (fun x => φ (Sum.inr x), (φ (Sum.inl 0), φ (Sum.inl 1), φ (Sum.inl 2), φ (Sum.inl 3)))
      invFun := fun p s => match s with
        | Sum.inl 0 => p.2.1 | Sum.inl 1 => p.2.2.1 | Sum.inl 2 => p.2.2.2.1 | Sum.inl 3 => p.2.2.2.2
        | Sum.inr x => p.1 x
      left_inv := fun φ => by funext s; rcases s with i | x; (fin_cases i <;> rfl); rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  have hR :
      ∑ col : Fin 4 ⊕ E → I,
        (∏ x : Fin 4 ⊕ E, C.qdim (col x)) *
          ∏ t : Fin 4 ⊕ R, tetWeight C col (match t with
            | Sum.inl 0 => ⟨Sum.inr a, Sum.inr b, Sum.inl 2, Sum.inl 0, Sum.inr e, Sum.inl 1⟩
            | Sum.inl 1 => ⟨Sum.inr e, Sum.inr c, Sum.inl 3, Sum.inl 0, Sum.inr d, Sum.inl 2⟩
            | Sum.inl 2 => ⟨Sum.inr b, Sum.inr c, Sum.inl 3, Sum.inl 1, Sum.inr f, Sum.inl 2⟩
            | Sum.inl 3 => ⟨Sum.inr a, Sum.inr f, Sum.inl 3, Sum.inl 0, Sum.inr d, Sum.inl 1⟩
            | Sum.inr r => (rest r).map Sum.inr) =
      ∑ p : (E → I) × (I × I × I × I),
        ((C.qdim p.2.1 * C.qdim p.2.2.1 * C.qdim p.2.2.2.1 * C.qdim p.2.2.2.2) * ∏ x : E, C.qdim (p.1 x)) *
        ((C.sixJ (p.1 a) (p.1 b) p.2.2.2.1 p.2.1 (p.1 e) p.2.2.1 *
          C.sixJ (p.1 e) (p.1 c) p.2.2.2.2 p.2.1 (p.1 d) p.2.2.2.1 *
          C.sixJ (p.1 b) (p.1 c) p.2.2.2.2 p.2.2.1 (p.1 f) p.2.2.2.1 *
          C.sixJ (p.1 a) (p.1 f) p.2.2.2.2 p.2.1 (p.1 d) p.2.2.1) *
         ∏ r : R, tetWeight C p.1 (rest r)) :=
    Fintype.sum_equiv equivCol _ _ fun φ => by
      rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fintype.prod_sum_type, Fin.prod_univ_four]
      simp only [tetWeight, Tetrahedron3D.map, equivCol, Equiv.coe_fn_mk]
  rw [hR, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  have hL : ∏ t : Unit ⊕ R, tetWeight C col (match t with
      | Sum.inl () => ⟨a, b, c, d, e, f⟩ | Sum.inr r => rest r) =
      C.sixJ (col a) (col b) (col c) (col d) (col e) (col f) * ∏ r : R, tetWeight C col (rest r) := by
    rw [Fintype.prod_sum_type, Fintype.prod_unique]; rfl
  rw [hL, ← C.tv_pachner_1_4_local (col a) (col b) (col c) (col d) (col e) (col f)]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

end EverythingIsALie.Gauge.TuraevViro3D
