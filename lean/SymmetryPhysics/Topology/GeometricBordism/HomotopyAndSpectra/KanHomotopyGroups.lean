/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanHomotopyGroupsCore
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Simplicial Homotopy Groups of Kan Complexes: Commutativity, Functoriality, and LES

Building on `KanHomotopyGroupsCore`, this module proves:

1. **Commutativity (`instCommGroupKanPi`):** for every Kan complex `X` and `n : ℕ`,
   `kanPi X x₀ (n + 2)` is a `CommGroup` via explicit `(n + 4)`-simplex commutator cancellation.
2. **Functoriality and pointed homotopy invariance (`kanPiMap`, `kanPiMonoidHom`,
   `kanPiMap_eq_of_relHomotopy`):** pointed simplicial maps induce group homomorphisms on
   `kanPi _ _ (n + 1)`, invariant under pointed simplicial homotopy.
3. **Long exact sequence of a Kan fibration (`kanFiber`, `kanFiber_kanComplex`,
   `kanFibrationBoundary`, `kanFibrationBoundaryHom`, `kanPi_exact_at_total`,
   `kanPi_exact_at_fiber`, `kanPi_exact_at_base`):** for any Kan fibration `p : E ⟶ B`
   (`HomotopicalAlgebra.Fibration p`) over a Kan complex `B`,
   `⋯ → π_{n+1}(B) → π_n(F) → π_n(E) → π_n(B) → ⋯` is exact in every degree down to `π₀`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen

namespace SymmetryPhysics.Topology.GeometricBordism.KanHomotopy

/-! ### 1. Commutativity of `kanPi X x₀ (n + 2)` (Simplicial Eckmann–Hilton) -/

section Commutativity

variable {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌}

private lemma fourFace_fill_k1 {n : ℕ} {f0 f1 f2 f3 z zf0 f3z rhs : X.PtSimplex (n + 2) x₀} (F : Δ[n + 3] ⟶ X)
    (hFlt : ∀ j : Fin (n + 4), j.1 < n → stdSimplex.δ j ≫ F = SSet.const x₀)
    (hF0_eq : stdSimplex.δ ⟨n, by omega⟩ ≫ F = f0.map) (hF1_eq : stdSimplex.δ ⟨n + 1, by omega⟩ ≫ F = f1.map)
    (hF2_eq : stdSimplex.δ ⟨n + 2, by omega⟩ ≫ F = f2.map) (hF3_eq : stdSimplex.δ ⟨n + 3, by omega⟩ ≫ F = f3.map)
    (hF0 : PtSimplex.MulStruct z f0 zf0 (Fin.last (n + 1))) (hF3 : PtSimplex.MulStruct f2 zf0 rhs (Fin.last n).castSucc)
    (hF4 : PtSimplex.MulStruct f3 z f3z (Fin.last n).castSucc) :
    Nonempty (PtSimplex.MulStruct f3z f1 rhs (Fin.last (n + 1))) := by
  let gfn : ∀ (a : Fin 5), a ≠ 1 → (Δ[n + 3] ⟶ X) := fun a _ =>
    if a = 0 then hF0.map else if a = 2 then F else if a = 3 then hF3.map else hF4.map
  obtain ⟨W, hWlt, hWeq⟩ := fillLastHorn (n := n) (r := 2) (1 : Fin 5) gfn
    (fun a _ j hj => by
      dsimp only [gfn]; split_ifs <;>
        first | exact hF0.δ_map_of_lt j (by change j.1 < n + 1; omega) | exact hFlt j hj
              | exact hF3.δ_map_of_lt j hj | exact hF4.δ_map_of_lt j hj)
    (fun a b ha hb hab => by
      fin_cases a <;> fin_cases b <;> try (simp at hab ha hb; done)
      · exact hF0.δ_castSucc_castSucc_map.trans hF0_eq.symm
      · exact hF0.δ_succ_castSucc_map.trans hF3.δ_castSucc_castSucc_map.symm
      · exact hF0.δ_succ_succ_map.trans hF4.δ_castSucc_castSucc_map.symm
      · exact hF2_eq.trans hF3.δ_succ_succ_map.symm
      · exact hF3_eq.trans hF4.δ_succ_succ_map.symm
      · exact (hF3.δ_map_of_gt ⟨n + 3, by omega⟩ (by change n + 2 < n + 3; omega)).trans
          (hF4.δ_map_of_gt ⟨n + 3, by omega⟩ (by change n + 2 < n + 3; omega)).symm)
  obtain ⟨hMlt, hMa⟩ := missingFace_eq (n := n) (r := 2) 1 W hWlt gfn hWeq
  exact ⟨⟨stdSimplex.δ (⟨n + 1, by omega⟩ : Fin (n + 5)) ≫ W,
    by simpa [gfn, Fin.last] using (hMa 1).trans hF1_eq,
    by simpa [gfn, Fin.last] using (hMa 2).trans hF3.δ_succ_castSucc_map,
    by simpa [gfn, Fin.last] using (hMa 3).trans hF4.δ_succ_castSucc_map,
    fun j hj => by
      by_cases hjn : j.1 < n
      · exact hMlt j hjn
      · have hlt : j.1 < n + 1 := by simpa [Fin.lt_def, Fin.last] using hj
        rw [show j = ⟨n, by omega⟩ from Fin.ext (by simp; omega)]
        simpa [gfn] using (hMa 0).trans (hF0.δ_map_of_lt ⟨n, by omega⟩ (by change n < n + 1; omega)),
    fun j hj => by exfalso; have := j.2; have : n + 3 < j.1 := (by simpa [Fin.lt_def, Fin.last] using hj); omega⟩⟩

private lemma mulStruct_i0_eq_mul_swap {n : ℕ} {a b c : X.PtSimplex (n + 2) x₀}
    (m : PtSimplex.MulStruct a b c (Fin.last n).castSucc) : kanPiMk c = kanPiMk b * kanPiMk a := by
  let r := PtSimplex.RelStruct.refl a (Fin.last n).succ.castSucc
  obtain ⟨m1⟩ := fourFace_fill_k1 r.map
    (fun j hj => r.δ_map_of_lt j (by change j.1 < n + 1; omega))
    (r.δ_map_of_lt ⟨n, by omega⟩ (by change n < n + 1; omega)) r.δ_castSucc_map r.δ_succ_map
    (r.δ_map_of_gt ⟨n + 3, by omega⟩ (by change n + 2 < n + 3; omega))
    (PtSimplex.MulStruct.mulOne b (Fin.last (n + 1))) m
    (PtSimplex.MulStruct.oneMul b (Fin.last n).castSucc)
  exact (kanPi_mul_eq_of_mulStruct m1).symm

/-- Every 4-face simplex `F : Δ[n + 3] ⟶ X` with faces `< n` constant satisfies `f3 * f1 = f0 * f2`. -/
lemma fourFace_mul_eq {n : ℕ} {f0 f1 f2 f3 : X.PtSimplex (n + 2) x₀} (F : Δ[n + 3] ⟶ X)
    (hFlt : ∀ j : Fin (n + 4), j.1 < n → stdSimplex.δ j ≫ F = SSet.const x₀)
    (hF0 : stdSimplex.δ ⟨n, by omega⟩ ≫ F = f0.map) (hF1 : stdSimplex.δ ⟨n + 1, by omega⟩ ≫ F = f1.map)
    (hF2 : stdSimplex.δ ⟨n + 2, by omega⟩ ≫ F = f2.map) (hF3 : stdSimplex.δ ⟨n + 3, by omega⟩ ≫ F = f3.map) :
    kanPiMk f3 * kanPiMk f1 = kanPiMk f0 * kanPiMk f2 := by
  obtain ⟨W, rhs, hlt, heq, hrhs⟩ := exists_ptHorn_fill (n := n) (r := 1) (X := X) (x₀ := x₀) 1
    (fun a _ => if a = 0 then f0 else if a = 2 then f2 else RelativeMorphism.const)
  let h3 : PtSimplex.MulStruct f2 f0 rhs (Fin.last n).castSucc :=
    ⟨W, heq 0 (by decide), hrhs, heq 2 (by decide), fun j hj => hlt j hj,
      fun j hj => by
        have hgt : n + 2 < j.1 := by simpa [Fin.lt_def, Fin.last] using hj
        rw [show j = ⟨n + 3, by omega⟩ from Fin.ext (by have := j.2; simp; omega)]
        exact heq 3 (by decide)⟩
  obtain ⟨m1⟩ := fourFace_fill_k1 F hFlt hF0 hF1 hF2 hF3
    (PtSimplex.MulStruct.oneMul f0 (Fin.last (n + 1))) h3
    (PtSimplex.MulStruct.mulOne f3 (Fin.last n).castSucc)
  rw [kanPi_mul_eq_of_mulStruct m1, mulStruct_i0_eq_mul_swap h3]

/-- Commutativity of `kanPi X x₀ (n + 2)` via explicit `(n + 4)`-simplex commutator cancellation. -/
theorem kanPi_mul_comm (n : ℕ) (a b : kanPi X x₀ (n + 2)) : a * b = b * a :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => by
    change kanPiMk x * kanPiMk y = kanPiMk y * kanPiMk x
    obtain ⟨F0, x', hF0lt, hF0eq, hF0x'⟩ := exists_ptHorn_fill (n := n) (r := 1) (X := X) (x₀ := x₀) 2
      (fun a _ => if a = 0 then x else RelativeMorphism.const)
    have hx'x : kanPiMk x * kanPiMk x' = 1 := by
      simpa [← kanPi_one_eq] using
        (fourFace_mul_eq F0 hF0lt (hF0eq 0 (by decide)) (hF0eq 1 (by decide)) hF0x' (hF0eq 3 (by decide))).symm
    obtain ⟨F3, z, hF3lt, hF3eq, hF3z⟩ := exists_ptHorn_fill (n := n) (r := 1) (X := X) (x₀ := x₀) 1
      (fun a _ => if a = 0 then x' else if a = 2 then RelativeMorphism.const else y)
    have hyz : kanPiMk y * kanPiMk z = kanPiMk x' := by
      simpa [← kanPi_one_eq] using
        fourFace_mul_eq F3 hF3lt (hF3eq 0 (by decide)) hF3z (hF3eq 2 (by decide)) (hF3eq 3 (by decide))
    obtain ⟨F1, w, hF1lt, hF1eq, hF1w⟩ := exists_ptHorn_fill (n := n) (r := 1) (X := X) (x₀ := x₀) 3
      (fun a _ => if a = 0 then x else if a = 1 then RelativeMorphism.const else z)
    have hwxz : kanPiMk w = kanPiMk x * kanPiMk z := by
      simpa [← kanPi_one_eq] using
        fourFace_mul_eq F1 hF1lt (hF1eq 0 (by decide)) (hF1eq 1 (by decide)) (hF1eq 2 (by decide)) hF1w
    let gfn : ∀ (a : Fin 5), a ≠ 4 → (Δ[n + 3] ⟶ X) := fun a _ =>
      if a = 0 then F0 else if a = 1 then F1 else if a = 3 then F3 else SSet.const x₀
    obtain ⟨W, hWlt, hWeq⟩ := fillLastHorn (n := n) (r := 2) (4 : Fin 5) gfn
      (fun a _ j hj => by dsimp only [gfn]; split_ifs <;> [exact hF0lt j hj; exact hF1lt j hj; exact hF3lt j hj; rfl])
      (fun a b ha hb hab => by
        fin_cases a <;> fin_cases b <;> try (simp at hab ha hb; done)
        · exact (hF0eq 0 (by decide)).trans (hF1eq 0 (by decide)).symm
        · exact hF0eq 1 (by decide)
        · exact hF0x'.trans (hF3eq 0 (by decide)).symm
        · exact hF1eq 1 (by decide)
        · exact (hF1eq 2 (by decide)).trans hF3z.symm
        · exact (hF3eq 2 (by decide)).symm)
    obtain ⟨hMlt, hMa⟩ := missingFace_eq (n := n) (r := 2) 4 W hWlt gfn hWeq
    have hyw : kanPiMk y * kanPiMk w = 1 := by
      simpa [← kanPi_one_eq] using fourFace_mul_eq (f0 := RelativeMorphism.const) (f2 := RelativeMorphism.const)
        (stdSimplex.δ (⟨n + 4, by omega⟩ : Fin (n + 5)) ≫ W) hMlt
        (by simpa [gfn] using (hMa 0).trans (hF0eq 3 (by decide))) (by simpa [gfn] using (hMa 1).trans hF1w)
        (by simpa [gfn] using hMa 2) (by simpa [gfn] using (hMa 3).trans (hF3eq 3 (by decide)))
    exact (mul_right_cancel (b := kanPiMk z) (by rw [mul_assoc, ← hwxz, hyw, mul_assoc, hyz, hx'x])).symm

/-- For every `n : ℕ`, `kanPi X x₀ (n + 2)` is a commutative group. -/
instance instCommGroupKanPi (n : ℕ) : CommGroup (kanPi X x₀ (n + 2)) := { instGroupKanPi (n + 1) with mul_comm := kanPi_mul_comm n }

end Commutativity

/-! ### 2. Functoriality and Pointed Homotopy Invariance -/

section Functoriality

private lemma const_comp_map {X Y Z : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : (SSet.const x₀ : Z ⟶ X) ≫ f = SSet.const y₀ := by
  ext ⟨⟨d⟩⟩ _; simp [← hf]

/-- Pushforward of a pointed simplex along a pointed simplicial map. -/
def ptSimplexMap {X Y : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {n : ℕ}
    (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x₀ = y₀) (s : X.PtSimplex n x₀) : Y.PtSimplex n y₀ where
  map := s.map ≫ f
  comm := by rw [← Category.assoc, s.comm, Category.assoc]; ext ⟨⟨d⟩⟩ _; simp [← hf]

/-- Induced map `f_* : kanPi X x₀ n → kanPi Y y₀ n` for any pointed simplicial map `f : (X, x₀) ⟶ (Y, y₀)`. -/
def kanPiMap {X Y : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ) : kanPi X x₀ n → kanPi Y y₀ n :=
  Quot.lift (fun s => kanPiMk (ptSimplexMap f hf s)) fun _ _ ⟨H⟩ => RelativeMorphism.Homotopy.eq
    { h := H.h ≫ f, h₀ := by rw [← Category.assoc, H.h₀]; rfl, h₁ := by rw [← Category.assoc, H.h₁]; rfl,
      rel := by rw [← Category.assoc, H.rel, Category.assoc, Category.assoc]; ext ⟨⟨d⟩⟩ _; simp [← hf] }

@[simp] lemma kanPiMap_mk {X Y : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ) (s : X.PtSimplex n x₀) : kanPiMap f hf n (kanPiMk s) = kanPiMk (ptSimplexMap f hf s) := rfl

@[simp] lemma kanPiMap_id {X : SSet.{0}} (x₀ : X _⦋0⦌) (n : ℕ) (a : kanPi X x₀ n) : kanPiMap (𝟙 X) rfl n a = a :=
  Quot.inductionOn a fun _ => congrArg kanPiMk (RelativeMorphism.ext (Category.comp_id _))

lemma kanPiMap_comp {X Y Z : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {z₀ : Z _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x₀ = y₀) (g : Y ⟶ Z) (hg : g.app (op ⦋0⦌) y₀ = z₀)
    (n : ℕ) (a : kanPi X x₀ n) :
    kanPiMap (f ≫ g) (by simp [hf, hg]) n a = kanPiMap g hg n (kanPiMap f hf n a) :=
  Quot.inductionOn a fun _ => congrArg kanPiMk (RelativeMorphism.ext (Category.assoc _ _ _).symm)

/-- Induced group homomorphism `f_* : kanPi X x₀ (n + 1) →* kanPi Y y₀ (n + 1)` between Kan complexes. -/
def kanPiMonoidHom {X Y : SSet.{0}} [KanComplex X] [KanComplex Y] {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ) : kanPi X x₀ (n + 1) →* kanPi Y y₀ (n + 1) where
  toFun := kanPiMap f hf (n + 1)
  map_one' := congrArg kanPiMk (RelativeMorphism.ext (const_comp_map f hf))
  map_mul' a b := Quot.inductionOn a fun s => Quot.inductionOn b fun t => by
    obtain ⟨st, ⟨m⟩⟩ := exists_mulStruct s t
    change kanPiMap f hf (n + 1) (kanPiMk s * kanPiMk t) = kanPiMk (ptSimplexMap f hf s) * kanPiMk (ptSimplexMap f hf t)
    rw [kanPi_mul_eq_of_mulStruct m, kanPiMap_mk]
    exact (kanPi_mul_eq_of_mulStruct (⟨m.map ≫ f, by rw [← Category.assoc, m.δ_castSucc_castSucc_map]; rfl,
      by rw [← Category.assoc, m.δ_succ_castSucc_map]; rfl, by rw [← Category.assoc, m.δ_succ_succ_map]; rfl,
      fun j hj => by rw [← Category.assoc, m.δ_map_of_lt j hj, const_comp_map f hf],
      fun j hj => by rw [← Category.assoc, m.δ_map_of_gt j hj, const_comp_map f hf]⟩ :
      PtSimplex.MulStruct (ptSimplexMap f hf s) (ptSimplexMap f hf t) (ptSimplexMap f hf st) (Fin.last n))).symm

/-- Pointed homotopy invariance: pointed homotopic maps induce the same map on `kanPi`. -/
lemma kanPiMap_eq_of_relHomotopy {X Y : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    {f g : X ⟶ Y} (hf : f.app (op ⦋0⦌) x₀ = y₀) (hg : g.app (op ⦋0⦌) x₀ = y₀)
    (H : RelativeMorphism.Homotopy (RelativeMorphism.ofSimplex₀ f x₀ y₀ hf)
      (RelativeMorphism.ofSimplex₀ g x₀ y₀ hg)) (n : ℕ) :
    kanPiMap f hf n = kanPiMap g hg n := by
  funext a; refine Quot.inductionOn a fun s => RelativeMorphism.Homotopy.eq
    { h := s.map ▷ Δ[1] ≫ H.h, h₀ := by rw [ι₀_comp_assoc, H.h₀]; rfl,
      h₁ := by rw [ι₁_comp_assoc, H.h₁]; rfl,
      rel := by rw [← Category.assoc, ← comp_whiskerRight, s.comm, comp_whiskerRight_assoc, H.rel]; ext ⟨⟨d⟩⟩ _; rfl }

end Functoriality

/-! ### 3. Kan Fibers and Long Exact Sequence of a Kan Fibration -/

section LongExactSequence

/-- Fiber of a simplicial morphism `p : E ⟶ B` over a vertex `b₀ : B _⦋0⦌`, as a subcomplex of `E`. -/
def kanFiber {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) : E.Subcomplex := (Subcomplex.ofSimplex b₀).preimage p

/-- Basepoint `0`-simplex of `kanFiber p (p.app (op ⦋0⦌) e₀)` determined by `e₀ : E _⦋0⦌`. -/
def kanFiberBase {E B : SSet.{0}} (p : E ⟶ B) (e₀ : E _⦋0⦌) : (kanFiber p (p.app (op ⦋0⦌) e₀) : SSet.{0}) _⦋0⦌ :=
  ⟨e₀, Subcomplex.mem_ofSimplex_obj _⟩

lemma kanFiber_mem_iff {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) {d : ℕ} (σ : E _⦋d⦌) :
    σ ∈ (kanFiber p b₀).obj (op ⦋d⦌) ↔ p.app (op ⦋d⦌) σ = constSimplex b₀ d := by
  simp only [kanFiber, Subcomplex.preimage_obj, Set.mem_preimage, Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨fun ⟨φ, hφ⟩ => ?_, fun h => ⟨⦋d⦌.const ⦋0⦌ 0, h.symm⟩⟩
  rw [← hφ, show φ = ⦋d⦌.const ⦋0⦌ 0 from by ext i; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom i).2)]

private lemma kanFiber_comp_p {E B X : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (g : X ⟶ kanFiber p b₀) :
    g ≫ (kanFiber p b₀).ι ≫ p = SSet.const b₀ := by
  ext ⟨⟨d⟩⟩ σ; exact (kanFiber_mem_iff p b₀ _).mp (g.app (op ⦋d⦌) σ).2

private def kanFiberLift {E B X : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) (g : X ⟶ E) (hg : g ≫ p = SSet.const b₀) :
    X ⟶ kanFiber p b₀ :=
  Subcomplex.lift g (by
    rintro ⟨⟨d⟩⟩ _ ⟨σ, rfl⟩
    exact (kanFiber_mem_iff p b₀ _).mpr (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋d⦌)) σ))

/-- The fiber of any Kan fibration `p : E ⟶ B` over any vertex `b₀` is a Kan complex. -/
instance kanFiber_kanComplex {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌) :
    KanComplex (kanFiber p b₀) := by
  rw [KanComplex.iff]; intro k i f hf
  have hcomp : horn.IsCompatible (fun j hj => f j hj ≫ (kanFiber p b₀).ι) := by
    obtain _ | k := k; · simp
    rw [horn.isCompatible_iff]; intro j l hj hl hjl; rw [← Category.assoc, ← Category.assoc, hf j l hj hl hjl]
  obtain ⟨φ, hφ, hφp⟩ := hcomp.exists_lift p (SSet.const b₀) (fun j hj => by rw [Category.assoc, kanFiber_comp_p]; rfl)
  exact ⟨kanFiberLift p b₀ φ hφp, fun j hj => by rw [← cancel_mono (kanFiber p b₀).ι, Category.assoc]; exact hφ j hj⟩

/-- If `p : E ⟶ B` is a Kan fibration and `B` is a Kan complex, then `E` is a Kan complex. -/
lemma total_kanComplex {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] [KanComplex B] : KanComplex E := by
  rw [KanComplex.iff]; intro k i f hf
  have hcompB : horn.IsCompatible (fun j hj => f j hj ≫ p) := by
    obtain _ | k := k; · simp
    rw [horn.isCompatible_iff]; intro j l hj hl hjl; rw [← Category.assoc, ← Category.assoc, hf j l hj hl hjl]
  obtain ⟨φ, hφ, _⟩ := hf.exists_lift p hcompB.liftOfKanComplex (fun j hj => (hcompB.δ_liftOfKanComplex j hj).symm)
  exact ⟨φ, hφ⟩

/-- A single-face nullhomotopy witness for `f : X.PtSimplex n x₀` at face index `k : Fin (n + 2)`. -/
def HasSingleFace {X : SSet.{0}} {x₀ : X _⦋0⦌} {n : ℕ} (f : X.PtSimplex n x₀) (k : Fin (n + 2)) : Prop :=
  ∃ H : Δ[n + 1] ⟶ X, stdSimplex.δ k ≫ H = f.map ∧ ∀ j : Fin (n + 2), j ≠ k → stdSimplex.δ j ≫ H = SSet.const x₀

private lemma hasSingleFace_step {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n : ℕ}
    (f : X.PtSimplex n x₀) (k : Fin (n + 1)) : HasSingleFace f k.castSucc ↔ HasSingleFace f k.succ := by
  let r₀ := PtSimplex.RelStruct.refl f k
  constructor
  · rintro ⟨H, hHk, hHne⟩
    let faces : ∀ (j : Fin (n + 3)) (_ : j ≠ k.succ.succ), Δ[n + 1] ⟶ X := fun j _ =>
      if j.1 = k.1 then H else if j.1 = k.1 + 1 then r₀.map else SSet.const x₀
    have hcomp : horn.IsCompatible faces := by
      rw [horn.isCompatible_iff]; intro j l hj hl hjl; dsimp only [faces]
      have hlj : j.1 < l.1 := hjl; have hln : l.1 ≠ k.1 + 2 := fun h => hl (Fin.ext h)
      by_cases hj0 : j.1 = k.1
      · rw [if_pos hj0, if_neg (by omega)]; by_cases hl1 : l.1 = k.1 + 1
        · rw [if_pos hl1, show l.pred _ = k.castSucc from Fin.ext (by simp; omega),
              show j.castPred _ = k.castSucc from Fin.ext (by simp; omega), hHk, r₀.δ_castSucc_map]
        · rw [if_neg hl1]; exact hHne _ (fun h => hl1 (by have := congrArg Fin.val h; simp at this; omega))
      · by_cases hj1 : j.1 = k.1 + 1
        · rw [if_neg hj0, if_pos hj1, if_neg (by omega), if_neg (by omega)]
          exact r₀.δ_map_of_gt _ (by change k.1 + 1 < l.1 - 1; omega)
        · rw [if_neg hj0, if_neg hj1]; split_ifs with hl0 hl1
          · exact (hHne _ (fun h => hj0 (by have := congrArg Fin.val h; simp at this; omega))).symm
          · exact (r₀.δ_map_of_lt _ (by change j.1 < k.1; omega)).symm
          · rfl
    refine ⟨stdSimplex.δ k.succ.succ ≫ hcomp.liftOfKanComplex, ?_, fun j hj => ?_⟩
    · rw [← Category.assoc, stdSimplex_δ_δ_of_lt (by change k.1 + 1 < k.1 + 2; omega), Category.assoc,
        show k.succ.succ.pred _ = k.succ from Fin.ext (by simp),
        hcomp.δ_liftOfKanComplex k.succ.castSucc (fun h => by have := congrArg Fin.val h; simp at this)]
      dsimp only [faces]; rw [if_neg (by simp), if_pos (by simp)]; exact r₀.δ_succ_map
    · by_cases hlt : j.1 < k.1 + 2
      · rw [← Category.assoc, stdSimplex_δ_δ_of_lt hlt, Category.assoc, show k.succ.succ.pred _ = k.succ from Fin.ext (by simp),
          hcomp.δ_liftOfKanComplex j.castSucc (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        dsimp only [faces]; split_ifs with h1' h2'
        · exact hHne k.succ (Fin.ne_of_gt Fin.castSucc_lt_succ)
        · exact absurd (Fin.ext (by simp at h2' ⊢; omega)) hj
        · rfl
      · rw [← Category.assoc, stdSimplex_δ_δ_of_ge (not_lt.mp hlt), Category.assoc,
          hcomp.δ_liftOfKanComplex j.succ (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        dsimp only [faces]; rw [if_neg (by simp; omega), if_neg (by simp; omega)]; rfl
  · rintro ⟨H, hHk, hHne⟩
    let faces : ∀ (j : Fin (n + 3)) (_ : j ≠ k.castSucc.castSucc), Δ[n + 1] ⟶ X := fun j _ =>
      if j.1 = k.1 + 1 then r₀.map else if j.1 = k.1 + 2 then H else SSet.const x₀
    have hcomp : horn.IsCompatible faces := by
      rw [horn.isCompatible_iff]; intro j l hj hl hjl; dsimp only [faces]
      have hlj : j.1 < l.1 := hjl; have hjn : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
      by_cases hj1 : j.1 = k.1 + 1
      · rw [if_pos hj1, if_neg (by omega)]; by_cases hl2 : l.1 = k.1 + 2
        · rw [if_pos hl2, show l.pred _ = k.succ from Fin.ext (by simp; omega),
              show j.castPred _ = k.succ from Fin.ext (by simp; omega), r₀.δ_succ_map, hHk]
        · rw [if_neg hl2]; exact r₀.δ_map_of_gt _ (by change k.1 + 1 < l.1 - 1; omega)
      · by_cases hj2 : j.1 = k.1 + 2
        · rw [if_neg hj1, if_pos hj2, if_neg (by omega), if_neg (by omega)]
          exact hHne _ (fun h => by have := congrArg Fin.val h; simp at this; omega)
        · rw [if_neg hj1, if_neg hj2]; split_ifs with hl1 hl2
          · exact (r₀.δ_map_of_lt _ (by change j.1 < k.1; omega)).symm
          · exact (hHne _ (fun h => hj1 (by have := congrArg Fin.val h; simp at this; omega))).symm
          · rfl
    refine ⟨stdSimplex.δ k.castSucc.castSucc ≫ hcomp.liftOfKanComplex, ?_, fun j hj => ?_⟩
    · rw [← Category.assoc, stdSimplex_δ_δ_of_ge (le_refl k.1), Category.assoc,
        show k.castSucc.castSucc.castPred _ = k.castSucc from Fin.ext rfl,
        hcomp.δ_liftOfKanComplex k.castSucc.succ (fun h => by have := congrArg Fin.val h; simp at this)]
      dsimp only [faces]; rw [if_pos (by simp)]; exact r₀.δ_castSucc_map
    · by_cases hlt : j.1 < k.1
      · rw [← Category.assoc, stdSimplex_δ_δ_of_lt hlt, Category.assoc,
          hcomp.δ_liftOfKanComplex j.castSucc (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        dsimp only [faces]; rw [if_neg (by simp; omega), if_neg (by simp; omega)]; rfl
      · rw [← Category.assoc, stdSimplex_δ_δ_of_ge (not_lt.mp hlt), Category.assoc,
          show k.castSucc.castSucc.castPred _ = k.castSucc from Fin.ext rfl,
          hcomp.δ_liftOfKanComplex j.succ (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        dsimp only [faces]; split_ifs with h1' h2'
        · exact absurd (Fin.ext (by simp at h1' ⊢; omega)) hj
        · exact hHne k.castSucc (Fin.ne_of_lt Fin.castSucc_lt_succ)
        · rfl

/-- In any Kan complex, `kanPiMk f = kanPiMk RelativeMorphism.const` iff `HasSingleFace f k` for any `k`. -/
lemma hasSingleFace_iff_eq_const {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n : ℕ}
    (f : X.PtSimplex n x₀) (k : Fin (n + 2)) :
    HasSingleFace f k ↔ kanPiMk f = kanPiMk RelativeMorphism.const := by
  have h0 : ∀ m : ℕ, ∀ (hm : m < n + 2), HasSingleFace f 0 ↔ HasSingleFace f ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; exact (ih (by omega)).trans (hasSingleFace_step f ⟨m, by omega⟩)
  rw [(h0 k.1 k.2).symm.trans (h0 n (by omega)),
      show (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc from rfl, kanPiMk_eq_iff]
  refine ⟨fun ⟨H, h1, h2⟩ => ⟨⟨H, h1, h2 _ (Fin.ne_of_gt Fin.castSucc_lt_succ),
      fun j hj => h2 j (Fin.ne_of_lt hj),
      fun j hj => by exfalso; have := j.2; have : n + 1 < j.1 := by simpa [Fin.lt_def, Fin.last] using hj
                     omega⟩⟩,
    fun ⟨r⟩ => ⟨r.map, r.δ_castSucc_map, fun j hj => by
      by_cases hlt : j < (Fin.last n).castSucc
      · exact r.δ_map_of_lt j hlt
      · have hge : n ≤ j.1 := by simpa [Fin.lt_def, Fin.last] using hlt
        have hne : j.1 ≠ n := fun h => hj (Fin.ext h)
        rw [show j = (Fin.last n).succ from Fin.ext (by have := j.2; simp; omega)]; exact r.δ_succ_map⟩⟩

section LES

variable {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] [KanComplex B] (e₀ : E _⦋0⦌)

omit [KanComplex B] in
private lemma lift_zero_horn_over {m : ℕ} (R : Δ[m + 2] ⟶ B)
    (hR0 : stdSimplex.δ 0 ≫ R = SSet.const (p.app (op ⦋0⦌) e₀))
    (faces : ∀ (j : Fin (m + 3)) (_ : j ≠ 0), Δ[m + 1] ⟶ E)
    (hfaces_ne : ∀ j hj (r : Fin (m + 2)), r ≠ 0 → stdSimplex.δ r ≫ faces j hj = SSet.const e₀)
    (hcomm : ∀ j hj, faces j hj ≫ p = stdSimplex.δ j ≫ R) :
    ∃ M : Δ[m + 1] ⟶ kanFiber p (p.app (op ⦋0⦌) e₀),
      ∀ j : Fin (m + 2), stdSimplex.δ j ≫ M ≫ (kanFiber p (p.app (op ⦋0⦌) e₀)).ι =
        stdSimplex.δ 0 ≫ faces j.succ (Fin.succ_ne_zero j) := by
  have hcomp : horn.IsCompatible faces := by
    rw [horn.isCompatible_iff]; intro j l hj hl hjl
    have hj0 : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hl0 : 0 < l.1 := lt_trans hj0 hjl
    rw [hfaces_ne j hj _ (fun h => by have := congrArg Fin.val h; simp at this; omega),
        hfaces_ne l hl _ (fun h => by have := congrArg Fin.val h; simp at this; omega)]
  obtain ⟨W, hW, hWp⟩ := hcomp.exists_lift p R hcomm
  refine ⟨kanFiberLift p (p.app (op ⦋0⦌) e₀) (stdSimplex.δ 0 ≫ W) (by rw [Category.assoc, hWp, hR0]), fun j => ?_⟩
  change stdSimplex.δ j ≫ stdSimplex.δ 0 ≫ W = _
  rw [← Category.assoc, stdSimplex_δ_δ_of_ge (Nat.zero_le _), Category.assoc, hW _ (Fin.succ_ne_zero _),
    show (0 : Fin (m + 3)).castPred _ = 0 from Fin.ext rfl]

omit [KanComplex B] in
private lemma exists_boundary_lift {n : ℕ} (β : B.PtSimplex (n + 1) (p.app (op ⦋0⦌) e₀)) :
    ∃ (α : Δ[n + 1] ⟶ E) (γ : (kanFiber p (p.app (op ⦋0⦌) e₀) : SSet.{0}).PtSimplex n (kanFiberBase p e₀)),
      α ≫ p = β.map ∧ (∀ j : Fin (n + 2), j ≠ 0 → stdSimplex.δ j ≫ α = SSet.const e₀) ∧
      stdSimplex.δ 0 ≫ α = γ.map ≫ (kanFiber p (p.app (op ⦋0⦌) e₀)).ι := by
  let faces : ∀ (j : Fin (n + 2)) (_ : j ≠ 0), Δ[n] ⟶ E := fun _ _ => SSet.const e₀
  have hcomp : horn.IsCompatible faces := by obtain _ | n := n <;> simp [horn.isCompatible_iff, faces]
  obtain ⟨α, hα, hαp⟩ := hcomp.exists_lift p β.map (fun j _ => by rw [PtSimplex.δ_map]; exact const_comp_map p rfl)
  let γ : (kanFiber p (p.app (op ⦋0⦌) e₀) : SSet.{0}).PtSimplex n (kanFiberBase p e₀) :=
    { map := kanFiberLift p (p.app (op ⦋0⦌) e₀) (stdSimplex.δ 0 ≫ α) (by rw [Category.assoc, hαp, PtSimplex.δ_map])
      comm := by
        obtain _ | n := n; · exact boundary.hom_ext₀
        refine boundary.hom_ext fun j => ?_
        rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, Category.assoc, boundary.ι_ι_assoc]
        change stdSimplex.δ j ≫ stdSimplex.δ 0 ≫ α = _
        rw [← Category.assoc, stdSimplex_δ_δ_of_ge (Nat.zero_le j.1), Category.assoc, hα j.succ (Fin.succ_ne_zero j)]; rfl }
  exact ⟨α, γ, hαp, hα, rfl⟩

omit [KanComplex B] in
private lemma kanFibrationBoundary_rel {n : ℕ} {β₁ β₂ : B.PtSimplex (n + 1) (p.app (op ⦋0⦌) e₀)}
    (R : PtSimplex.RelStruct β₁ β₂ (Fin.last (n + 1)))
    {α₁ α₂ : Δ[n + 1] ⟶ E} {γ₁ γ₂ : (kanFiber p (p.app (op ⦋0⦌) e₀) : SSet.{0}).PtSimplex n (kanFiberBase p e₀)}
    (hα₁p : α₁ ≫ p = β₁.map) (hα₁_ne : ∀ j : Fin (n + 2), j ≠ 0 → stdSimplex.δ j ≫ α₁ = SSet.const e₀)
    (hα₁_0 : stdSimplex.δ 0 ≫ α₁ = γ₁.map ≫ (kanFiber p (p.app (op ⦋0⦌) e₀)).ι)
    (hα₂p : α₂ ≫ p = β₂.map) (hα₂_ne : ∀ j : Fin (n + 2), j ≠ 0 → stdSimplex.δ j ≫ α₂ = SSet.const e₀)
    (hα₂_0 : stdSimplex.δ 0 ≫ α₂ = γ₂.map ≫ (kanFiber p (p.app (op ⦋0⦌) e₀)).ι) :
    kanPiMk γ₁ = kanPiMk γ₂ := by
  let faces : ∀ (j : Fin (n + 3)) (_ : j ≠ 0), Δ[n + 1] ⟶ E := fun j _ =>
    if j.1 = n + 1 then α₁ else if j.1 = n + 2 then α₂ else SSet.const e₀
  obtain ⟨m, hδ⟩ := lift_zero_horn_over p e₀ R.map (R.δ_map_of_lt 0 (by change 0 < n + 1; omega)) faces
    (fun j _ r hr => by dsimp only [faces]; split_ifs <;> [exact hα₁_ne r hr; exact hα₂_ne r hr; rfl])
    (fun j _ => by
      dsimp only [faces]; split_ifs with h1 h2
      · rw [show j = (Fin.last (n + 1)).castSucc from Fin.ext (by simp [h1])]; exact hα₁p.trans R.δ_castSucc_map.symm
      · rw [show j = (Fin.last (n + 1)).succ from Fin.ext (by simp [h2])]; exact hα₂p.trans R.δ_succ_map.symm
      · rw [R.δ_map_of_lt j (by have := j.2; change j.1 < n + 1; omega)]; exact const_comp_map p rfl)
  refine kanPiMk_eq_of_relStruct_last { map := m, δ_castSucc_map := ?_, δ_succ_map := ?_, δ_map_of_lt := ?_, δ_map_of_gt := ?_ }
  · rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, hδ]; dsimp only [faces]; simp [hα₁_0]
  · rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, hδ]; dsimp only [faces]; simp [hα₂_0]
  · intro j hj; rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, hδ]
    have : j.1 < n := hj; dsimp only [faces]; rw [if_neg (by simp; omega), if_neg (by simp; omega)]; rfl
  · intro j hj; exfalso; have := j.2; have : n + 1 < j.1 := (by simpa [Fin.lt_def, Fin.last] using hj); omega

/-- Connecting map `∂ : π_{n + 1}(B, b₀) → π_n(F, f₀)` of a Kan fibration `p : E ⟶ B`. -/
def kanFibrationBoundary (n : ℕ) :
    kanPi B (p.app (op ⦋0⦌) e₀) (n + 1) → kanPi (kanFiber p (p.app (op ⦋0⦌) e₀)) (kanFiberBase p e₀) n :=
  Quot.lift (fun β => kanPiMk (exists_boundary_lift p e₀ β).choose_spec.choose) fun β₁ β₂ ⟨H⟩ => by
    obtain ⟨R⟩ := homotopy_to_relStruct_last H
    obtain ⟨h1, h2, h3⟩ := (exists_boundary_lift p e₀ β₁).choose_spec.choose_spec
    obtain ⟨h4, h5, h6⟩ := (exists_boundary_lift p e₀ β₂).choose_spec.choose_spec
    exact kanFibrationBoundary_rel p e₀ R h1 h2 h3 h4 h5 h6

private lemma kanFibrationBoundary_eq_of_lift {n : ℕ} {β : B.PtSimplex (n + 1) (p.app (op ⦋0⦌) e₀)}
    {α : Δ[n + 1] ⟶ E} {γ : (kanFiber p (p.app (op ⦋0⦌) e₀) : SSet.{0}).PtSimplex n (kanFiberBase p e₀)}
    (hαp : α ≫ p = β.map) (hα_ne : ∀ j : Fin (n + 2), j ≠ 0 → stdSimplex.δ j ≫ α = SSet.const e₀)
    (hα_0 : stdSimplex.δ 0 ≫ α = γ.map ≫ (kanFiber p (p.app (op ⦋0⦌) e₀)).ι) :
    kanFibrationBoundary p e₀ n (kanPiMk β) = kanPiMk γ := by
  obtain ⟨h1, h2, h3⟩ := (exists_boundary_lift p e₀ β).choose_spec.choose_spec
  exact kanFibrationBoundary_rel p e₀ (PtSimplex.RelStruct.refl β (Fin.last (n + 1))) h1 h2 h3 hαp hα_ne hα_0

/-- Connecting homomorphism `∂ : π_{n + 2}(B, b₀) →* π_{n + 1}(F, f₀)` of a Kan fibration. -/
def kanFibrationBoundaryHom (n : ℕ) :
    kanPi B (p.app (op ⦋0⦌) e₀) (n + 2) →* kanPi (kanFiber p (p.app (op ⦋0⦌) e₀)) (kanFiberBase p e₀) (n + 1) where
  toFun := kanFibrationBoundary p e₀ (n + 1)
  map_one' := kanFibrationBoundary_eq_of_lift p e₀ (β := RelativeMorphism.const)
    (α := SSet.const e₀) (γ := RelativeMorphism.const) (const_comp_map p rfl) (fun _ _ => rfl) rfl
  map_mul' a b := Quot.inductionOn a fun β₁ => Quot.inductionOn b fun β₂ => by
    obtain ⟨β₃, ⟨M⟩⟩ := exists_mulStruct β₁ β₂
    obtain ⟨α₁, γ₁, hα₁p, hα₁_ne, hα₁_0⟩ := exists_boundary_lift p e₀ β₁
    obtain ⟨α₂, γ₂, hα₂p, hα₂_ne, hα₂_0⟩ := exists_boundary_lift p e₀ β₂
    obtain ⟨α₃, γ₃, hα₃p, hα₃_ne, hα₃_0⟩ := exists_boundary_lift p e₀ β₃
    change kanFibrationBoundary p e₀ (n + 1) (kanPiMk β₁ * kanPiMk β₂) =
      kanFibrationBoundary p e₀ (n + 1) (kanPiMk β₁) * kanFibrationBoundary p e₀ (n + 1) (kanPiMk β₂)
    rw [kanPi_mul_eq_of_mulStruct M, kanFibrationBoundary_eq_of_lift p e₀ hα₁p hα₁_ne hα₁_0,
      kanFibrationBoundary_eq_of_lift p e₀ hα₂p hα₂_ne hα₂_0,
      kanFibrationBoundary_eq_of_lift p e₀ hα₃p hα₃_ne hα₃_0]
    let faces : ∀ (j : Fin (n + 4)) (_ : j ≠ 0), Δ[n + 2] ⟶ E := fun j _ =>
      if j.1 = n + 1 then α₂ else if j.1 = n + 2 then α₃ else if j.1 = n + 3 then α₁ else SSet.const e₀
    obtain ⟨m, hδ⟩ := lift_zero_horn_over p e₀ M.map (M.δ_map_of_lt 0 (by change 0 < n + 1; omega)) faces
      (fun j _ r hr => by dsimp only [faces]; split_ifs <;> [exact hα₂_ne r hr; exact hα₃_ne r hr; exact hα₁_ne r hr; rfl])
      (fun j _ => by
        dsimp only [faces]; split_ifs with h1 h2 h3
        · rw [show j = (Fin.last (n + 1)).castSucc.castSucc from Fin.ext (by simp [h1])]; exact hα₂p.trans M.δ_castSucc_castSucc_map.symm
        · rw [show j = (Fin.last (n + 1)).castSucc.succ from Fin.ext (by simp [h2])]; exact hα₃p.trans M.δ_succ_castSucc_map.symm
        · rw [show j = (Fin.last (n + 1)).succ.succ from Fin.ext (by simp [h3])]; exact hα₁p.trans M.δ_succ_succ_map.symm
        · rw [M.δ_map_of_lt j (by have := j.2; change j.1 < n + 1; omega)]; exact const_comp_map p rfl)
    refine (kanPi_mul_eq_of_mulStruct (⟨m, ?_, ?_, ?_, ?_, ?_⟩ : PtSimplex.MulStruct γ₁ γ₂ γ₃ (Fin.last n))).symm
    · rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, hδ]; dsimp only [faces]; simp [hα₂_0]
    · rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, hδ]; dsimp only [faces]; simp [hα₃_0]
    · rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, hδ]; dsimp only [faces]; simp [hα₁_0]
    · intro j hj; rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, hδ]
      have : j.1 < n := hj; dsimp only [faces]
      rw [if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]; rfl
    · intro j hj; exfalso; have := j.2; have : n + 2 < j.1 := (by simpa [Fin.lt_def, Fin.last] using hj); omega

/-- **Exactness at `π_n(E)`:** `p_*(x) = 1 ↔ x ∈ im(i_*)`. -/
theorem kanPi_exact_at_total (n : ℕ) (x : kanPi E e₀ n) :
    kanPiMap p rfl n x = kanPiMk RelativeMorphism.const ↔
      ∃ y : kanPi (kanFiber p (p.app (op ⦋0⦌) e₀)) (kanFiberBase p e₀) n,
        kanPiMap (kanFiber p (p.app (op ⦋0⦌) e₀)).ι rfl n y = x := by
  have : KanComplex E := total_kanComplex p
  refine Quot.inductionOn x fun α => ⟨fun h => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨R⟩ := kanPiMk_eq_iff.mp h
    let faces : ∀ (j : Fin (n + 2)) (_ : j ≠ (Fin.last n).succ), Δ[n] ⟶ E := fun j _ =>
      if j = (Fin.last n).castSucc then α.map else SSet.const e₀
    have hcomp : horn.IsCompatible faces := by
      obtain _ | n := n; · simp
      rw [horn.isCompatible_iff]; intro j k _ _ hjk; dsimp only [faces]
      split_ifs with h1 h2 h3
      · exact absurd (h1.trans h2.symm) (ne_of_lt hjk)
      · exact PtSimplex.δ_map α _
      · exact (PtSimplex.δ_map α _).symm
      · rfl
    obtain ⟨W, hW, hWp⟩ := hcomp.exists_lift p R.map (fun j hj => by
      dsimp only [faces]; split_ifs with h1
      · subst h1; exact R.δ_castSucc_map.symm
      · rw [R.δ_map_of_lt j (by
          have : j.1 ≠ n := fun h => h1 (Fin.ext h); have : j.1 ≠ n + 1 := fun h => hj (Fin.ext h)
          have := j.2; change j.1 < n; omega)]; exact const_comp_map p rfl)
    let γ : (kanFiber p (p.app (op ⦋0⦌) e₀) : SSet.{0}).PtSimplex n (kanFiberBase p e₀) :=
      { map := kanFiberLift p (p.app (op ⦋0⦌) e₀) (stdSimplex.δ (Fin.last n).succ ≫ W)
          (by rw [Category.assoc, hWp]; exact R.δ_succ_map)
        comm := by
          obtain _ | n := n; · exact boundary.hom_ext₀
          refine boundary.hom_ext fun j => ?_
          rw [← cancel_mono (kanFiber p (p.app (op ⦋0⦌) e₀)).ι, Category.assoc, Category.assoc, boundary.ι_ι_assoc]
          change stdSimplex.δ j ≫ stdSimplex.δ (Fin.last (n + 1)).succ ≫ W = SSet.const e₀
          rw [← Category.assoc, stdSimplex_δ_δ_of_lt (by have := j.2; change j.1 < n + 2; omega), Category.assoc,
            hW j.castSucc (fun h => Nat.ne_of_lt j.2 (by simpa [Fin.ext_iff] using h))]
          dsimp only [faces]; split_ifs <;> [exact PtSimplex.δ_map α _; rfl] }
    refine ⟨kanPiMk γ, (kanPiMk_eq_of_relStruct_last { map := W, δ_castSucc_map := ?_, δ_succ_map := rfl, δ_map_of_lt := ?_, δ_map_of_gt := ?_ }).symm⟩
    · rw [hW _ (Fin.ne_of_lt Fin.castSucc_lt_succ)]; simp [faces]
    · intro j hj; rw [hW j (Fin.ne_of_lt (lt_trans hj Fin.castSucc_lt_succ))]; simp [faces, Fin.ne_of_lt hj]; rfl
    · intro j hj; exfalso; have := j.2; have : n + 1 < j.1 := (by simpa [Fin.lt_def, Fin.last] using hj); omega
  · rw [← hy]
    refine Quot.inductionOn y fun γ => congrArg kanPiMk (RelativeMorphism.ext ?_)
    exact kanFiber_comp_p p (p.app (op ⦋0⦌) e₀) γ.map

/-- **Exactness at `π_n(F)`:** `i_*(y) = 1 ↔ y ∈ im(∂)`. -/
theorem kanPi_exact_at_fiber (n : ℕ) (y : kanPi (kanFiber p (p.app (op ⦋0⦌) e₀)) (kanFiberBase p e₀) n) :
    kanPiMap (kanFiber p (p.app (op ⦋0⦌) e₀)).ι rfl n y = kanPiMk RelativeMorphism.const ↔
      ∃ z : kanPi B (p.app (op ⦋0⦌) e₀) (n + 1), kanFibrationBoundary p e₀ n z = y := by
  have : KanComplex E := total_kanComplex p
  refine Quot.inductionOn y fun γ => ⟨fun h => ?_, fun ⟨z, hz⟩ => ?_⟩
  · obtain ⟨α, hα0, hαne⟩ := (hasSingleFace_iff_eq_const (ptSimplexMap (kanFiber p (p.app (op ⦋0⦌) e₀)).ι rfl γ) 0).mpr h
    let β : B.PtSimplex (n + 1) (p.app (op ⦋0⦌) e₀) := ptSimplexOfFaces (α ≫ p) fun j => by
      by_cases hj : j = 0
      · subst hj; rw [← Category.assoc, hα0]; exact kanFiber_comp_p p (p.app (op ⦋0⦌) e₀) γ.map
      · rw [← Category.assoc, hαne j hj]; exact const_comp_map p rfl
    exact ⟨kanPiMk β, kanFibrationBoundary_eq_of_lift p e₀ rfl hαne hα0⟩
  · rw [← hz]; refine Quot.inductionOn z fun β => ?_
    obtain ⟨α, γ', hαp, hαne, hα0⟩ := exists_boundary_lift p e₀ β
    change kanPiMap _ _ _ (kanFibrationBoundary p e₀ n (kanPiMk β)) = _
    rw [kanFibrationBoundary_eq_of_lift p e₀ hαp hαne hα0, kanPiMap_mk]
    exact (hasSingleFace_iff_eq_const (ptSimplexMap (kanFiber p (p.app (op ⦋0⦌) e₀)).ι rfl γ') 0).mp ⟨α, hα0, hαne⟩

/-- **Exactness at `π_{n + 1}(B)`:** `∂(z) = 1 ↔ z ∈ im(p_*)`. -/
theorem kanPi_exact_at_base (n : ℕ) (z : kanPi B (p.app (op ⦋0⦌) e₀) (n + 1)) :
    kanFibrationBoundary p e₀ n z = kanPiMk RelativeMorphism.const ↔
      ∃ x : kanPi E e₀ (n + 1), kanPiMap p rfl (n + 1) x = z := by
  have : KanComplex E := total_kanComplex p
  refine Quot.inductionOn z fun β => ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨α, γ, hαp, hαne, hα0⟩ := exists_boundary_lift p e₀ β
    change kanFibrationBoundary p e₀ n (kanPiMk β) = _ at h
    rw [kanFibrationBoundary_eq_of_lift p e₀ hαp hαne hα0] at h
    let k1 : Fin (n + 2) := ⟨1, by omega⟩
    obtain ⟨H, hH1, hHne⟩ := (hasSingleFace_iff_eq_const γ k1).mpr h
    let bR := PtSimplex.RelStruct.refl β k1
    let faces : ∀ (j : Fin (n + 3)) (_ : j ≠ k1.castSucc), Δ[n + 1] ⟶ E := fun j _ =>
      if j.1 = 0 then H ≫ (kanFiber p (p.app (op ⦋0⦌) e₀)).ι else if j.1 = 2 then α else SSet.const e₀
    have hcomp : horn.IsCompatible faces := by
      rw [horn.isCompatible_iff]; intro j l hj hl hjl; dsimp only [faces]
      have hlj : j.1 < l.1 := hjl; have hj1 : j.1 ≠ 1 := fun h => hj (Fin.ext h); have hl1 : l.1 ≠ 1 := fun h => hl (Fin.ext h)
      by_cases hj0 : j.1 = 0
      · rw [if_pos hj0, if_neg (by omega)]; by_cases hl2 : l.1 = 2
        · rw [if_pos hl2, show l.pred _ = k1 from Fin.ext (by simp [hl2, k1]),
              show j.castPred _ = 0 from Fin.ext (by simp [hj0]), ← Category.assoc, hH1, hα0]
        · rw [if_neg hl2, ← Category.assoc, hHne _ (fun e => hl2 (by have := congrArg Fin.val e; simp [k1] at this; omega))]; rfl
      · by_cases hj2 : j.1 = 2
        · rw [if_neg hj0, if_pos hj2, if_neg (by omega), if_neg (by omega)]
          exact hαne _ (fun e => by have := congrArg Fin.val e; simp at this; omega)
        · rw [if_neg hj0, if_neg hj2, if_neg (by omega), if_neg (by omega)]; rfl
    obtain ⟨W, hW, hWp⟩ := hcomp.exists_lift p bR.map (fun j hj => by
      dsimp only [faces]; split_ifs with h0 h2
      · rw [show j = 0 from Fin.ext h0, bR.δ_map_of_lt 0 (by change (0 : ℕ) < 1; omega)]
        exact kanFiber_comp_p p (p.app (op ⦋0⦌) e₀) H
      · rw [show j = k1.succ from Fin.ext (by change j.1 = 2; exact h2)]; exact hαp.trans bR.δ_succ_map.symm
      · rw [bR.δ_map_of_gt j (by have : j.1 ≠ 1 := fun h => hj (Fin.ext h); change 2 < j.1; omega)]; exact const_comp_map p rfl)
    let α' : E.PtSimplex (n + 1) e₀ := ptSimplexOfFaces (stdSimplex.δ k1.castSucc ≫ W) fun j => by
      by_cases hj0 : j = 0
      · subst hj0
        rw [← Category.assoc, stdSimplex_δ_δ_of_lt (by change 0 < 1; omega), Category.assoc,
          hW (0 : Fin (n + 2)).castSucc (fun h => by have := congrArg Fin.val h; simp [k1] at this)]
        dsimp only [faces]; rw [if_pos (by simp), ← Category.assoc, hHne _ (fun h => by have := congrArg Fin.val h; simp [k1] at this)]; rfl
      · rw [← Category.assoc, stdSimplex_δ_δ_of_ge (by have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h); change 1 ≤ j.1; omega), Category.assoc,
          hW j.succ (fun h => hj0 (Fin.ext (by have := congrArg Fin.val h; simp [k1] at this; omega)))]
        dsimp only [faces]; split_ifs with h1 h2
        · exfalso; simp at h1
        · exact hαne _ (fun h => by have := congrArg Fin.val h; simp [k1] at this)
        · rfl
    refine ⟨kanPiMk α', congrArg kanPiMk (RelativeMorphism.ext ?_)⟩
    change (stdSimplex.δ k1.castSucc ≫ W) ≫ p = β.map; rw [Category.assoc, hWp, bR.δ_castSucc_map]
  · rw [← hx]; refine Quot.inductionOn x fun α => ?_
    exact kanFibrationBoundary_eq_of_lift p e₀ (α := α.map) (γ := RelativeMorphism.const) rfl
      (fun j _ => PtSimplex.δ_map α j) (PtSimplex.δ_map α 0)

end LES

/-- Concrete sanity check: all homotopy groups of the point `Δ[0]` are trivial. -/
theorem kanPi_point_subsingleton (n : ℕ) :
    Subsingleton (kanPi Δ[0] (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) n) :=
  ⟨fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
    congrArg kanPiMk (RelativeMorphism.ext (by ext))⟩

end LongExactSequence

end SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
