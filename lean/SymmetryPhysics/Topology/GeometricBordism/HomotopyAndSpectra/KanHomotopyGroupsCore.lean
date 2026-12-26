/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Simplicial Homotopy Groups of Kan Complexes: Core Group Structure

For any Kan complex `X : SSet.{0}` and basepoint `x₀ : X _⦋0⦌`, this module defines the
`n`-th simplicial homotopy set `kanPi X x₀ n` as relative homotopy classes of maps
`(Δ[n], ∂Δ[n]) ⟶ (X, x₀)` and establishes its core algebraic structure:

1. **Generic horn-filling helpers (`fillLastHorn`, `missingFace_eq`, `exists_ptHorn_fill`)**
   for horns whose initial faces `< n` are constant at `x₀`.
2. **Combinatorial characterization (`kanPiMk_eq_iff`):** relative prism homotopy on
   `X.PtSimplex n x₀` coincides with `SSet.PtSimplex.RelStruct f g (Fin.last n)` for every `n`.
3. **Connected components (`kanPiZeroEquiv`):** `kanPi X x₀ 0 ≃ SSet.π₀ X`.
4. **Group structure (`instGroupKanPi`):** Kan horn-composition via `SSet.PtSimplex.MulStruct`
   endows `kanPi X x₀ (n + 1)` with a genuine `Group` structure for all `n : ℕ`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet

namespace SymmetryPhysics.Topology.GeometricBordism.KanHomotopy

/-! ### 1. Basic Helpers and Generic Horn-Filling Lemma -/

/-- Canonical basepoint `0`-simplex inside `ofSimplex x₀`. -/
def baseObj {X : SSet.{0}} (x₀ : X _⦋0⦌) : (Subcomplex.ofSimplex x₀ : SSet.{0}) _⦋0⦌ :=
  ⟨x₀, Subcomplex.mem_ofSimplex_obj x₀⟩

/-- The `n`-th simplicial homotopy set/group `π_n(X, x₀) := [(Δ[n], ∂Δ[n]), (X, x₀)]`. -/
abbrev kanPi (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) : Type :=
  RelativeMorphism.HomotopyClass ∂Δ[n] (Subcomplex.ofSimplex x₀) (SSet.const (baseObj x₀))

/-- Quotient projection `X.PtSimplex n x₀ → kanPi X x₀ n`. -/
abbrev kanPiMk {X : SSet.{0}} {x₀ : X _⦋0⦌} {n : ℕ} (f : X.PtSimplex n x₀) : kanPi X x₀ n :=
  f.homotopyClass

/-- Build a pointed simplex `X.PtSimplex (n + 1) x₀` from a map `Δ[n + 1] ⟶ X` with constant faces. -/
def ptSimplexOfFaces {X : SSet.{0}} {x₀ : X _⦋0⦌} {n : ℕ} (f : Δ[n + 1] ⟶ X)
    (hf : ∀ i : Fin (n + 2), stdSimplex.δ i ≫ f = SSet.const x₀) : X.PtSimplex (n + 1) x₀ where
  map := f
  comm := boundary.hom_ext fun i => by rw [boundary.ι_ι_assoc, hf i]; rfl

/-- Build a `0`-dimensional pointed simplex from any vertex `x : X _⦋0⦌`. -/
def ptSimplexZero {X : SSet.{0}} (x₀ x : X _⦋0⦌) : X.PtSimplex 0 x₀ where
  map := SSet.yonedaEquiv.symm x
  comm := boundary.hom_ext₀

/-- Constant `d`-simplex at `x₀` in `X`. -/
abbrev constSimplex {X : SSet.{0}} (x₀ : X _⦋0⦌) (d : ℕ) : X _⦋d⦌ :=
  X.map (⦋d⦌.const ⦋0⦌ 0).op x₀

lemma stdSimplex_δ_δ_of_lt {m : ℕ} {a : Fin (m + 2)} {b : Fin (m + 3)} (h : a.1 < b.1) :
    stdSimplex.δ.{0} a ≫ stdSimplex.δ b =
      stdSimplex.δ (b.pred (by intro h0; subst h0; simp at h)) ≫ stdSimplex.δ a.castSucc := by
  have h1 : SimplexCategory.δ a ≫ SimplexCategory.δ b =
      SimplexCategory.δ (b.pred (by intro h0; subst h0; simp at h)) ≫ SimplexCategory.δ a.castSucc := by
    have hle : a ≤ b.pred (by intro h0; subst h0; simp at h) := by change a.1 ≤ b.1 - 1; omega
    simpa [Fin.succ_pred] using SimplexCategory.δ_comp_δ hle
  change stdSimplex.{0}.map (SimplexCategory.δ a) ≫ stdSimplex.{0}.map (SimplexCategory.δ b) =
    stdSimplex.{0}.map (SimplexCategory.δ (b.pred _)) ≫ stdSimplex.{0}.map (SimplexCategory.δ a.castSucc)
  rw [← Functor.map_comp stdSimplex.{0}, ← Functor.map_comp stdSimplex.{0}, h1]

lemma stdSimplex_δ_δ_of_ge {m : ℕ} {a : Fin (m + 2)} {b : Fin (m + 3)} (h : b.1 ≤ a.1) :
    stdSimplex.δ.{0} a ≫ stdSimplex.δ b =
      stdSimplex.δ (b.castPred (by intro hl; subst hl; have := a.2; simp at h; omega)) ≫ stdSimplex.δ a.succ :=
  (stdSimplex_δ_δ_of_lt (show (b.castPred _).1 < a.succ.1 by simp; omega)).symm

/-- Generic horn filler for `Λ[n + r + 2, n + k]` whose faces `< n` are `const x₀`
and whose remaining faces `a ≠ k` are given by `g a ha : Δ[n + r + 1] ⟶ X`. -/
lemma fillLastHorn {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n r : ℕ} (k : Fin (r + 3))
    (g : ∀ (a : Fin (r + 3)), a ≠ k → (Δ[n + r + 1] ⟶ X))
    (hg_lt : ∀ (a : Fin (r + 3)) (ha : a ≠ k) (j : Fin (n + r + 2)), j.1 < n →
      stdSimplex.δ j ≫ g a ha = SSet.const x₀)
    (hg_pair : ∀ (a b : Fin (r + 3)) (ha : a ≠ k) (hb : b ≠ k) (hab : a < b),
      stdSimplex.δ (⟨n + b.1 - 1, by omega⟩ : Fin (n + r + 2)) ≫ g a ha =
        stdSimplex.δ (⟨n + a.1, by omega⟩ : Fin (n + r + 2)) ≫ g b hb) :
    ∃ W : Δ[n + r + 2] ⟶ X,
      (∀ j : Fin (n + r + 3), j.1 < n → stdSimplex.δ j ≫ W = SSet.const x₀) ∧
      (∀ (a : Fin (r + 3)) (ha : a ≠ k), stdSimplex.δ (⟨n + a.1, by omega⟩ : Fin (n + r + 3)) ≫ W = g a ha) := by
  let ik : Fin (n + r + 3) := ⟨n + k.1, by omega⟩
  let faces : ∀ (j : Fin (n + r + 3)) (_ : j ≠ ik), Δ[n + r + 1] ⟶ X := fun j hj =>
    if h : n ≤ j.1 then
      g ⟨j.1 - n, by omega⟩ (fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simp [ik] at this ⊢; omega)))
    else SSet.const x₀
  have hcomp : horn.IsCompatible faces := by
    rw [horn.isCompatible_iff]; intro j l hj hl hjl
    have hjl' : j.1 < l.1 := hjl; dsimp only [faces]
    by_cases hjn : n ≤ j.1
    · have hln : n ≤ l.1 := le_trans hjn (le_of_lt hjl')
      rw [dif_pos hjn, dif_pos hln]
      let a : Fin (r + 3) := ⟨j.1 - n, by omega⟩; let b : Fin (r + 3) := ⟨l.1 - n, by omega⟩
      have ha2 : a.1 < r + 3 := a.2; have hb2 : b.1 < r + 3 := b.2
      have hbp : 0 < b.1 := by change 0 < l.1 - n; omega
      have hjl2 : j.1 < n + r + 2 := by omega
      have ha_eq : n + a.1 = j.1 := by change n + (j.1 - n) = j.1; omega
      have h := hg_pair a b (fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simp [a, ik] at this ⊢; omega)))
        (fun heq => hl (Fin.ext (by have := congrArg Fin.val heq; simp [b, ik] at this ⊢; omega)))
        (by change j.1 - n < l.1 - n; omega)
      have hp : l.pred (Fin.ne_zero_of_lt hjl) = ⟨n + b.1 - 1, by omega⟩ :=
        Fin.ext (by change l.1 - 1 = n + (l.1 - n) - 1; omega)
      have hc : j.castPred (Fin.ne_last_of_lt hjl) = ⟨n + a.1, by omega⟩ :=
        Fin.ext (by change j.1 = n + (j.1 - n); omega)
      rw [hp, hc]; exact h
    · rw [dif_neg hjn]
      by_cases hln : n ≤ l.1
      · rw [dif_pos hln]
        exact (hg_lt ⟨l.1 - n, by omega⟩
          (fun heq => hl (Fin.ext (by have := congrArg Fin.val heq; simp [ik] at this ⊢; omega)))
          (j.castPred (Fin.ne_last_of_lt hjl)) (by change j.1 < n; omega)).symm
      · rw [dif_neg hln]; rfl
  let W := hcomp.liftOfKanComplex
  refine ⟨W, fun j hj => ?_, fun a ha => ?_⟩
  · rw [hcomp.δ_liftOfKanComplex j (by intro h; have := congrArg Fin.val h; simp [ik] at this; omega)]
    simp [faces, not_le.mpr hj]
  · have hne : (⟨n + a.1, by omega⟩ : Fin (n + r + 3)) ≠ ik := by
      intro h; apply ha; apply Fin.ext; have := congrArg Fin.val h; simp [ik] at this; omega
    rw [hcomp.δ_liftOfKanComplex _ hne]
    simp only [faces, Nat.le_add_right, dite_true, Nat.add_sub_cancel_left]

/-- Face extraction for the missing face `δ_{n + k} W` of `fillLastHorn`. -/
lemma missingFace_eq {X : SSet.{0}} {x₀ : X _⦋0⦌} {n r : ℕ} (k : Fin (r + 3))
    (W : Δ[n + r + 2] ⟶ X)
    (hW_lt : ∀ j : Fin (n + r + 3), j.1 < n → stdSimplex.δ j ≫ W = SSet.const x₀)
    (hW_a : ∀ (a : Fin (r + 3)) (ha : a ≠ k), Δ[n + r + 1] ⟶ X)
    (hW_eq : ∀ (a : Fin (r + 3)) (ha : a ≠ k), stdSimplex.δ (⟨n + a.1, by omega⟩ : Fin (n + r + 3)) ≫ W = hW_a a ha) :
    (∀ j : Fin (n + r + 2), j.1 < n →
      stdSimplex.δ j ≫ stdSimplex.δ (⟨n + k.1, by omega⟩ : Fin (n + r + 3)) ≫ W = SSet.const x₀) ∧
    (∀ (a : Fin (r + 2)),
      stdSimplex.δ (⟨n + a.1, by omega⟩ : Fin (n + r + 2)) ≫
        stdSimplex.δ (⟨n + k.1, by omega⟩ : Fin (n + r + 3)) ≫ W =
        if h : a.1 < k.1 then
          stdSimplex.δ (⟨n + k.1 - 1, by omega⟩ : Fin (n + r + 2)) ≫ hW_a a.castSucc (Fin.ne_of_lt h)
        else
          stdSimplex.δ (⟨n + k.1, by omega⟩ : Fin (n + r + 2)) ≫
            hW_a a.succ (by intro heq; have := congrArg Fin.val heq; simp at this; omega)) := by
  refine ⟨fun j hj => ?_, fun a => ?_⟩
  · rw [← Category.assoc, stdSimplex_δ_δ_of_lt (by change j.1 < n + k.1; omega), Category.assoc,
      hW_lt j.castSucc (by change j.1 < n; omega)]; rfl
  · by_cases h : a.1 < k.1
    · rw [dif_pos h, ← Category.assoc, stdSimplex_δ_δ_of_lt (by change n + a.1 < n + k.1; omega), Category.assoc]
      have hk0 : (⟨n + k.1, by omega⟩ : Fin (n + r + 3)) ≠ 0 := fun heq => by
        have h0 : n + k.1 = 0 := congrArg Fin.val heq; omega
      have h1 : (⟨n + k.1, by omega⟩ : Fin (n + r + 3)).pred hk0 = ⟨n + k.1 - 1, by omega⟩ := Fin.ext (by simp)
      have h2 : (⟨n + a.1, by omega⟩ : Fin (n + r + 2)).castSucc = ⟨n + a.castSucc.1, by omega⟩ := Fin.ext (by simp)
      rw [h1, h2, hW_eq a.castSucc (Fin.ne_of_lt h)]
    · rw [dif_neg h, ← Category.assoc, stdSimplex_δ_δ_of_ge (by change n + k.1 ≤ n + a.1; omega), Category.assoc]
      have ha2 : a.1 < r + 2 := a.2; have hka : k.1 ≤ a.1 := not_lt.mp h
      have hkl : (⟨n + k.1, by omega⟩ : Fin (n + r + 3)) ≠ Fin.last (n + r + 2) := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have h1 : (⟨n + k.1, by omega⟩ : Fin (n + r + 3)).castPred hkl = ⟨n + k.1, by omega⟩ := by ext; rfl
      have h2 : (⟨n + a.1, by omega⟩ : Fin (n + r + 2)).succ = ⟨n + a.succ.1, by omega⟩ := by
        apply Fin.ext; simp [Fin.val_succ]; omega
      rw [h1, h2, hW_eq a.succ (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]

/-! ### 2. Equivalence of Relative Prism Homotopy and `PtSimplex.RelStruct` -/

lemma relStruct_last_trans {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n : ℕ}
    {f g h : X.PtSimplex n x₀}
    (r₁ : PtSimplex.RelStruct f g (Fin.last n)) (r₂ : PtSimplex.RelStruct g h (Fin.last n)) :
    Nonempty (PtSimplex.RelStruct f h (Fin.last n)) := by
  let gfn : ∀ (a : Fin 3), a ≠ 1 → (Δ[n + 1] ⟶ X) := fun a _ => if a = 0 then r₁.map else r₂.map
  obtain ⟨W, hWlt, hWeq⟩ := fillLastHorn (n := n) (r := 0) (1 : Fin 3) gfn
    (fun a _ j hj => by dsimp only [gfn]; split_ifs <;> [exact r₁.δ_map_of_lt j hj; exact r₂.δ_map_of_lt j hj])
    (fun a b ha hb hab => by
      fin_cases a <;> fin_cases b <;> try (simp at hab ha hb; done)
      exact r₁.δ_succ_map.trans r₂.δ_castSucc_map.symm)
  obtain ⟨hMlt, hMa⟩ := missingFace_eq (n := n) (r := 0) 1 W hWlt gfn hWeq
  exact ⟨{
    map := stdSimplex.δ (⟨n + 1, by omega⟩ : Fin (n + 3)) ≫ W
    δ_castSucc_map := by simpa [gfn, Fin.last] using (hMa 0).trans r₁.δ_castSucc_map
    δ_succ_map := by simpa [gfn, Fin.last] using (hMa 1).trans r₂.δ_succ_map
    δ_map_of_lt := fun j hj => hMlt j hj
    δ_map_of_gt := fun j hj => by have := j.2; have : n + 1 < j.1 := hj; omega }⟩

lemma relStruct_last_symm {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n : ℕ}
    {f g : X.PtSimplex n x₀} (r : PtSimplex.RelStruct f g (Fin.last n)) :
    Nonempty (PtSimplex.RelStruct g f (Fin.last n)) := by
  let r₀ := PtSimplex.RelStruct.refl f (Fin.last n)
  let gfn : ∀ (a : Fin 3), a ≠ 2 → (Δ[n + 1] ⟶ X) := fun a _ => if a = 0 then r.map else r₀.map
  obtain ⟨W, hWlt, hWeq⟩ := fillLastHorn (n := n) (r := 0) (2 : Fin 3) gfn
    (fun a _ j hj => by dsimp only [gfn]; split_ifs <;> [exact r.δ_map_of_lt j hj; exact r₀.δ_map_of_lt j hj])
    (fun a b ha hb hab => by
      fin_cases a <;> fin_cases b <;> try (simp at hab ha hb; done)
      exact r.δ_castSucc_map.trans r₀.δ_castSucc_map.symm)
  obtain ⟨hMlt, hMa⟩ := missingFace_eq (n := n) (r := 0) 2 W hWlt gfn hWeq
  exact ⟨{
    map := stdSimplex.δ (⟨n + 2, by omega⟩ : Fin (n + 3)) ≫ W
    δ_castSucc_map := by simpa [gfn, Fin.last] using (hMa 0).trans r.δ_succ_map
    δ_succ_map := by simpa [gfn, Fin.last] using (hMa 1).trans r₀.δ_succ_map
    δ_map_of_lt := fun j hj => hMlt j hj
    δ_map_of_gt := fun j hj => by have := j.2; have : n + 1 < j.1 := hj; omega }⟩

private def prismToSuccSimplex (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[n + 1] where
  app := fun ⟨⟨d⟩⟩ => TypeCat.ofHom fun p =>
    stdSimplex.objMk.{0} (n := ⦋n + 1⦌) (m := op ⦋d⦌)
      { toFun := fun a => if p.1 a = Fin.last n ∧ p.2 a = 1 then Fin.last (n + 1) else (p.1 a).castSucc
        monotone' := fun a b hab => by
          have h1 : p.1 a ≤ p.1 b := stdSimplex.monotone_apply p.1 hab
          have h2 : (p.2 a).1 ≤ (p.2 b).1 := stdSimplex.monotone_apply p.2 hab
          dsimp only; split_ifs with ha hb hb
          · exact le_rfl
          · exfalso; apply hb; refine ⟨le_antisymm (Fin.le_last _) (ha.1 ▸ h1), ?_⟩
            have h2a : (p.2 a).1 = 1 := congrArg Fin.val ha.2
            have := (p.2 b).2; exact Fin.ext (by omega)
          · exact Fin.le_last _
          · exact Fin.castSucc_le_castSucc_iff.mpr h1 }
  naturality := fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ _ => by ext p a; rfl

private def predOfNe {n d : ℕ} (φ : (Δ[n + 1] : SSet.{0}) _⦋d⦌)
    (v : Fin (n + 2)) (hv : ∀ a, φ a ≠ v) : (Δ[n] : SSet.{0}) _⦋d⦌ :=
  stdSimplex.objMk.{0} (n := ⦋n⦌) (m := op ⦋d⦌)
    { toFun := fun a => ⟨if (φ a).1 < v.1 then (φ a).1 else (φ a).1 - 1, by
        show _ < n + 1; have := (φ a).2; have := v.2; have : (φ a).1 ≠ v.1 := fun h => hv a (Fin.ext h); split_ifs <;> omega⟩
      monotone' := fun a b hab => by
        have hm : (φ a).1 ≤ (φ b).1 := stdSimplex.monotone_apply φ hab
        have : (φ a).1 ≠ v.1 := fun h => hv a (Fin.ext h); have : (φ b).1 ≠ v.1 := fun h => hv b (Fin.ext h)
        change (if (φ a).1 < v.1 then (φ a).1 else (φ a).1 - 1) ≤
          (if (φ b).1 < v.1 then (φ b).1 else (φ b).1 - 1); split_ifs <;> omega }

private lemma predOfNe_δ {n d : ℕ} (v : Fin (n + 2)) (ψ : (Δ[n] : SSet.{0}) _⦋d⦌) :
    predOfNe ((stdSimplex.δ v).app (op ⦋d⦌) ψ) v (fun a => Fin.succAbove_ne v (ψ a)) = ψ := by
  apply stdSimplex.ext; intro a; apply Fin.ext
  change (if (v.succAbove (ψ a)).1 < v.1 then (v.succAbove (ψ a)).1 else (v.succAbove (ψ a)).1 - 1) = (ψ a).1
  by_cases h : (ψ a).castSucc < v
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (show ((ψ a).castSucc : ℕ) < v.1 from h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), if_neg (by
      have : v.1 ≤ (ψ a).1 := not_lt.mp h; simp [Fin.val_succ]; omega)]; simp

private lemma δ_predOfNe {n d : ℕ} (φ : (Δ[n + 1] : SSet.{0}) _⦋d⦌)
    (v : Fin (n + 2)) (hv : ∀ a, φ a ≠ v) :
    (stdSimplex.δ v).app (op ⦋d⦌) (predOfNe φ v hv) = φ := by
  apply stdSimplex.ext; intro a; apply Fin.ext
  have hne : (φ a).1 ≠ v.1 := fun h => hv a (Fin.ext h)
  change (v.succAbove (predOfNe φ v hv a)).1 = (φ a).1
  by_cases h : (φ a).1 < v.1
  · have hlt : (predOfNe φ v hv a).castSucc < v := by change (if (φ a).1 < v.1 then (φ a).1 else (φ a).1 - 1) < v.1; rw [if_pos h]; exact h
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; change (if (φ a).1 < v.1 then (φ a).1 else (φ a).1 - 1) = (φ a).1; rw [if_pos h]
  · have hge : v ≤ (predOfNe φ v hv a).castSucc := by
      change v.1 ≤ (if (φ a).1 < v.1 then (φ a).1 else (φ a).1 - 1); rw [if_neg h]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hge]; change (if (φ a).1 < v.1 then (φ a).1 else (φ a).1 - 1) + 1 = (φ a).1; rw [if_neg h]; omega

private lemma predOfNe_mem_boundary {n d : ℕ} {φ : (Δ[n + 1] : SSet.{0}) _⦋d⦌}
    {v w : Fin (n + 2)} (hvw : w ≠ v) (hv : ∀ a, φ a ≠ v) (hw : ∀ a, φ a ≠ w) :
    predOfNe φ v hv ∈ ∂Δ[n].obj (op ⦋d⦌) := by
  rw [mem_boundary_iff_notMem_range]
  refine ⟨⟨if w.1 < v.1 then w.1 else w.1 - 1, by
    have := w.2; have := v.2; have : w.1 ≠ v.1 := fun h => hvw (Fin.ext h); split_ifs <;> omega⟩,
    fun ⟨a, ha⟩ => ?_⟩
  have h1 : (if (φ a).1 < v.1 then (φ a).1 else (φ a).1 - 1) = (if w.1 < v.1 then w.1 else w.1 - 1) := congrArg Fin.val ha
  have : (φ a).1 ≠ v.1 := fun h => hv a (Fin.ext h); have : (φ a).1 ≠ w.1 := fun h => hw a (Fin.ext h)
  have : w.1 ≠ v.1 := fun h => hvw (Fin.ext h); split_ifs at h1 <;> omega

/-- Any `RelStruct f g (Fin.last n)` induces a relative prism homotopy `Homotopy g f`. -/
def relStruct_last_to_homotopy_symm {X : SSet.{0}} {x₀ : X _⦋0⦌} {n : ℕ}
    {f g : X.PtSimplex n x₀} (r : PtSimplex.RelStruct f g (Fin.last n)) :
    RelativeMorphism.Homotopy g f where
  h := prismToSuccSimplex n ≫ r.map
  h₀ := by
    have hfac : ι₀ ≫ prismToSuccSimplex n = stdSimplex.δ (Fin.last n).succ := by
      ext ⟨⟨d⟩⟩ σ a
      change (if σ a = Fin.last n ∧ (0 : Fin 2) = 1 then Fin.last (n + 1) else (σ a).castSucc).1 =
        ((Fin.last n).succ.succAbove (σ a)).1
      simp [Fin.succAbove_last]
    rw [← Category.assoc, hfac, r.δ_succ_map]
  h₁ := by
    have hfac : ι₁ ≫ prismToSuccSimplex n = stdSimplex.δ (Fin.last n).castSucc := by
      ext ⟨⟨d⟩⟩ σ a
      change (if σ a = Fin.last n ∧ (1 : Fin 2) = 1 then Fin.last (n + 1) else (σ a).castSucc).1 =
        ((Fin.last n).castSucc.succAbove (σ a)).1
      by_cases h : σ a = Fin.last n
      · rw [if_pos ⟨h, rfl⟩, h]; simp [Fin.succAbove]
      · rw [if_neg (fun hc => h hc.1), Fin.succAbove_of_castSucc_lt _ _
          (Fin.castSucc_lt_castSucc_iff.mpr (lt_of_le_of_ne (Fin.le_last _) h))]
    rw [← Category.assoc, hfac, r.δ_castSucc_map]
  rel := by
    ext ⟨⟨d⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
    rw [mem_boundary_iff_notMem_range] at hσ; rcases hσ with ⟨j, hj⟩
    change r.map.app (op ⦋d⦌) ((prismToSuccSimplex n).app (op ⦋d⦌) (σ, τ)) = constSimplex x₀ d
    by_cases hjn : j = Fin.last n
    · subst hjn
      have hfac : (prismToSuccSimplex n).app (op ⦋d⦌) (σ, τ) = (stdSimplex.δ (Fin.last n).succ).app (op ⦋d⦌) σ := by
        apply stdSimplex.ext; intro a
        change (if σ a = Fin.last n ∧ τ a = 1 then Fin.last (n + 1) else (σ a).castSucc) = (Fin.last n).succ.succAbove (σ a)
        rw [if_neg (fun hc => hj ⟨a, hc.1⟩), show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n, Fin.succAbove_last]
      rw [hfac]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app r.δ_succ_map (op ⦋d⦌)) σ).trans
        (g.map_eq_of_mem σ ((mem_boundary_iff_notMem_range _).mpr ⟨Fin.last n, hj⟩))
    · have hjlt : j.castSucc < (Fin.last n).castSucc :=
        Fin.castSucc_lt_castSucc_iff.mpr (lt_of_le_of_ne (Fin.le_last _) hjn)
      have hne : ∀ c, ((prismToSuccSimplex n).app (op ⦋d⦌) (σ, τ)) c ≠ j.castSucc := fun c hc => by
        simp only [prismToSuccSimplex, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, stdSimplex.objMk_apply,
          OrderHom.coe_mk] at hc
        split_ifs at hc with h
        · have := congrArg Fin.val hc; simp at this; omega
        · exact hj ⟨c, Fin.castSucc_injective _ hc⟩
      rw [← δ_predOfNe ((prismToSuccSimplex n).app (op ⦋d⦌) (σ, τ)) j.castSucc hne]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (r.δ_map_of_lt j.castSucc hjlt) (op ⦋d⦌)) _

lemma kanPiMk_eq_of_relStruct_last {X : SSet.{0}} {x₀ : X _⦋0⦌} {n : ℕ}
    {f g : X.PtSimplex n x₀} (r : PtSimplex.RelStruct f g (Fin.last n)) : kanPiMk f = kanPiMk g :=
  (relStruct_last_to_homotopy_symm r).eq.symm

/-- Every relative prism homotopy `H : Homotopy f g` in a Kan complex induces a `RelStruct f g (Fin.last n)`. -/
lemma homotopy_to_relStruct_last {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n : ℕ}
    {f g : X.PtSimplex n x₀} (H : RelativeMorphism.Homotopy f g) :
    Nonempty (PtSimplex.RelStruct f g (Fin.last n)) := by
  classical
  let s₀ := PtSimplex.RelStruct.refl f (Fin.last n)
  let evalBdy : ∀ (d : ℕ), ((∂Δ[n + 1] : SSet.{0}) ⊗ Δ[1]) _⦋d⦌ → X _⦋d⦌ := fun d p =>
    if h1 : ∀ a, p.1.1 a ≠ (Fin.last n).succ then H.h.app (op ⦋d⦌) (predOfNe p.1.1 (Fin.last n).succ h1, p.2)
    else if h2 : ∀ a, p.1.1 a ≠ (Fin.last n).castSucc then f.map.app (op ⦋d⦌) (predOfNe p.1.1 (Fin.last n).castSucc h2)
    else constSimplex x₀ d
  have hH_const : ∀ (d : ℕ) (ψ : (Δ[n + 1] : SSet.{0}) _⦋d⦌) (τ' : Δ[1] _⦋d⦌) (h1 : ∀ a, ψ a ≠ (Fin.last n).succ)
      (j : Fin (n + 2)), j ≠ (Fin.last n).succ → (∀ a, ψ a ≠ j) →
      H.h.app (op ⦋d⦌) (predOfNe ψ (Fin.last n).succ h1, τ') = constSimplex x₀ d := fun d ψ τ' h1 j hjn hj => by
    let p : ((∂Δ[n] : SSet.{0}) ⊗ Δ[1]) _⦋d⦌ := (⟨predOfNe ψ (Fin.last n).succ h1, predOfNe_mem_boundary hjn h1 hj⟩, τ')
    exact ConcreteCategory.congr_hom (NatTrans.congr_app H.rel (op ⦋d⦌)) p
  have hf_const : ∀ (d : ℕ) (ψ : (Δ[n + 1] : SSet.{0}) _⦋d⦌) (h2 : ∀ a, ψ a ≠ (Fin.last n).castSucc)
      (j : Fin (n + 2)), j ≠ (Fin.last n).castSucc → (∀ a, ψ a ≠ j) →
      f.map.app (op ⦋d⦌) (predOfNe ψ (Fin.last n).castSucc h2) = constSimplex x₀ d := fun d ψ h2 j hjn hj =>
    f.map_eq_of_mem _ (predOfNe_mem_boundary hjn h2 hj)
  let gBdy : ((∂Δ[n + 1] : SSet.{0}) ⊗ Δ[1]) ⟶ X :=
    { app := fun ⟨⟨d⟩⟩ => TypeCat.ofHom (evalBdy d)
      naturality := fun ⟨⟨d₁⟩⟩ ⟨⟨d₂⟩⟩ α => by
        ext ⟨⟨φ, hφ⟩, τ⟩
        change evalBdy d₂ (⟨Δ[n + 1].map α φ, _⟩, Δ[1].map α τ) = X.map α (evalBdy d₁ (⟨φ, hφ⟩, τ))
        dsimp only [evalBdy]
        by_cases h1 : ∀ a, φ a ≠ (Fin.last n).succ
        · have h1' : ∀ a, (Δ[n + 1].map α φ) a ≠ (Fin.last n).succ := fun a => h1 _
          rw [dif_pos h1', dif_pos h1]
          let p : (Δ[n] ⊗ Δ[1]) _⦋d₁⦌ := (predOfNe φ (Fin.last n).succ h1, τ)
          exact ConcreteCategory.congr_hom (H.h.naturality α) p
        · by_cases h2 : ∀ a, φ a ≠ (Fin.last n).castSucc
          · have h2' : ∀ a, (Δ[n + 1].map α φ) a ≠ (Fin.last n).castSucc := fun a => h2 _
            rw [dif_neg h1, dif_pos h2]
            by_cases h1' : ∀ a, (Δ[n + 1].map α φ) a ≠ (Fin.last n).succ
            · rw [dif_pos h1', hH_const _ _ _ h1' (Fin.last n).castSucc (Fin.ne_of_lt Fin.castSucc_lt_succ) h2']
              exact (hf_const _ _ h2' (Fin.last n).succ (Fin.ne_of_gt Fin.castSucc_lt_succ) h1').symm.trans
                (ConcreteCategory.congr_hom (f.map.naturality α) (predOfNe φ (Fin.last n).castSucc h2))
            · rw [dif_neg h1', dif_pos h2']
              exact ConcreteCategory.congr_hom (f.map.naturality α) (predOfNe φ (Fin.last n).castSucc h2)
          · rw [dif_neg h1, dif_neg h2]
            rcases (mem_boundary_iff_notMem_range φ).mp hφ with ⟨j, hj⟩
            have hj1 : j ≠ (Fin.last n).succ := fun heq => h1 fun a ha => hj ⟨a, ha.trans heq.symm⟩
            have hj2 : j ≠ (Fin.last n).castSucc := fun heq => h2 fun a ha => hj ⟨a, ha.trans heq.symm⟩
            have hj' : ∀ a, (Δ[n + 1].map α φ) a ≠ j := fun a ha => hj ⟨_, ha⟩
            rw [show X.map α (constSimplex x₀ d₁) = constSimplex x₀ d₂ by rw [← types_comp_apply (X.map _), ← X.map_comp]; rfl]
            by_cases h1' : ∀ a, (Δ[n + 1].map α φ) a ≠ (Fin.last n).succ
            · rw [dif_pos h1', hH_const _ _ _ h1' j hj1 hj']
            · by_cases h2' : ∀ a, (Δ[n + 1].map α φ) a ≠ (Fin.last n).castSucc
              · rw [dif_neg h1', dif_pos h2', hf_const _ _ h2' j hj2 hj']
              · rw [dif_neg h1', dif_neg h2'] }
  let gBot : (Δ[n + 1] ⊗ (Λ[1, 0] : SSet.{0})) ⟶ X := fst _ _ ≫ s₀.map
  have hagree : (∂Δ[n + 1].ι ▷ (Λ[1, 0] : SSet.{0})) ≫ gBot = ((∂Δ[n + 1] : SSet.{0}) ◁ Λ[1, 0].ι) ≫ gBdy := by
    ext ⟨⟨d⟩⟩ ⟨⟨φ, hφ⟩, ⟨τ, hτ⟩⟩
    have hτ0 : τ = (SSet.const (stdSimplex.obj₀Equiv.{0}.symm 0)).app (op ⦋d⦌) (stdSimplex.objMk (m := op ⦋d⦌) .id) := by
      apply stdSimplex.ext; intro a
      rcases (mem_horn_iff_notMem_range τ 0).mp hτ with ⟨j, hj0, hj⟩
      have hj1 : j = 1 := by fin_cases j; exact (hj0 rfl).elim; rfl
      match h : τ a with
      | 0 => rfl
      | 1 => exact (hj ⟨a, h.trans hj1.symm⟩).elim
    change s₀.map.app (op ⦋d⦌) φ = evalBdy d (⟨φ, hφ⟩, τ); dsimp only [evalBdy]
    by_cases h1 : ∀ a, φ a ≠ (Fin.last n).succ
    · rw [dif_pos h1, hτ0]; conv_lhs => rw [← δ_predOfNe φ (Fin.last n).succ h1]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app s₀.δ_succ_map (op ⦋d⦌)) _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋d⦌)) _).symm
    · by_cases h2 : ∀ a, φ a ≠ (Fin.last n).castSucc
      · rw [dif_neg h1, dif_pos h2]; conv_lhs => rw [← δ_predOfNe φ (Fin.last n).castSucc h2]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app s₀.δ_castSucc_map (op ⦋d⦌)) _
      · rw [dif_neg h1, dif_neg h2]
        rcases (mem_boundary_iff_notMem_range φ).mp hφ with ⟨j, hj⟩
        have hjlt : j < (Fin.last n).castSucc := by
          have : j.1 ≠ n + 1 := fun h => h1 fun a ha => hj ⟨a, ha.trans (Fin.ext h).symm⟩
          have : j.1 ≠ n := fun h => h2 fun a ha => hj ⟨a, ha.trans (Fin.ext h).symm⟩
          have := j.2; change j.1 < n; omega
        conv_lhs => rw [← δ_predOfNe φ j (fun a ha => hj ⟨a, ha⟩)]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (s₀.δ_map_of_lt j hjlt) (op ⦋d⦌)) _
  let gU := (Subcomplex.unionProd.isPushout ∂Δ[n + 1] Λ[1, 0]).desc gBot gBdy hagree
  have han := anodyneExtensions_unionProd_ι ∂Δ[n + 1] Λ[1, 0] (anodyneExtensions.horn_ι (n := 1) 0)
  have : HasLiftingProperty (∂Δ[n + 1].unionProd Λ[1, 0]).ι (terminal.from X) :=
    han (terminal.from X) (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq : CommSq gU (∂Δ[n + 1].unionProd Λ[1, 0]).ι (terminal.from X) (terminal.from _) := ⟨by simp⟩
  let Φ : Δ[n + 1] ⊗ Δ[1] ⟶ X := sq.lift
  have hΦ : ∂Δ[n + 1].ι ▷ Δ[1] ≫ Φ = gBdy := by
    rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left]
    exact (Subcomplex.unionProd.isPushout ∂Δ[n + 1] Λ[1, 0]).inr_desc gBot gBdy hagree
  have hface : ∀ (j : Fin (n + 2)) (d : ℕ) (ψ : (Δ[n] : SSet.{0}) _⦋d⦌),
      (stdSimplex.δ j ≫ ι₁ ≫ Φ).app (op ⦋d⦌) ψ =
        evalBdy d (⟨(stdSimplex.δ j).app (op ⦋d⦌) ψ,
          (mem_boundary_iff_notMem_range _).mpr ⟨j, fun ⟨a, ha⟩ => Fin.succAbove_ne _ _ ha⟩⟩,
          (SSet.const (stdSimplex.obj₀Equiv.{0}.symm 1)).app (op ⦋d⦌) (stdSimplex.objMk (m := op ⦋d⦌) .id)) := fun j d ψ => by
    let p : ((∂Δ[n + 1] : SSet.{0}) ⊗ Δ[1]) _⦋d⦌ :=
      (⟨(stdSimplex.δ j).app (op ⦋d⦌) ψ, (mem_boundary_iff_notMem_range _).mpr ⟨j, fun ⟨a, ha⟩ => Fin.succAbove_ne _ _ ha⟩⟩,
       (SSet.const (stdSimplex.obj₀Equiv.{0}.symm 1)).app (op ⦋d⦌) (stdSimplex.objMk (m := op ⦋d⦌) .id))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋d⦌)) p
  refine ⟨{ map := ι₁ ≫ Φ, δ_castSucc_map := ?_, δ_succ_map := ?_, δ_map_of_lt := ?_, δ_map_of_gt := ?_ }⟩
  · ext ⟨⟨d⟩⟩ ψ; change (stdSimplex.δ (Fin.last n).castSucc ≫ ι₁ ≫ Φ).app (op ⦋d⦌) ψ = _; rw [hface]; dsimp only [evalBdy]
    have h2 : ∀ a, ((stdSimplex.δ (Fin.last n).castSucc).app (op ⦋d⦌) ψ) a ≠ (Fin.last n).castSucc := fun a => Fin.succAbove_ne _ _
    by_cases h1' : ∀ a, ((stdSimplex.δ (Fin.last n).castSucc).app (op ⦋d⦌) ψ) a ≠ (Fin.last n).succ
    · rw [dif_pos h1', hH_const _ _ _ h1' (Fin.last n).castSucc (Fin.ne_of_lt Fin.castSucc_lt_succ) h2]
      have hfm : ψ ∈ ∂Δ[n].obj (op ⦋d⦌) := by
        have := predOfNe_mem_boundary (Fin.ne_of_gt Fin.castSucc_lt_succ) h2 h1'; rwa [predOfNe_δ] at this
      exact (f.map_eq_of_mem ψ hfm).symm
    · rw [dif_neg h1', dif_pos h2, predOfNe_δ]; rfl
  · ext ⟨⟨d⟩⟩ ψ; change (stdSimplex.δ (Fin.last n).succ ≫ ι₁ ≫ Φ).app (op ⦋d⦌) ψ = _; rw [hface]; dsimp only [evalBdy]
    have h1' : ∀ a, ((stdSimplex.δ (Fin.last n).succ).app (op ⦋d⦌) ψ) a ≠ (Fin.last n).succ := fun a => Fin.succAbove_ne _ _
    rw [dif_pos h1', predOfNe_δ]; exact ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋d⦌)) ψ
  · intro j hj; ext ⟨⟨d⟩⟩ ψ; change (stdSimplex.δ j ≫ ι₁ ≫ Φ).app (op ⦋d⦌) ψ = constSimplex x₀ d; rw [hface]; dsimp only [evalBdy]
    have hj' : ∀ a, ((stdSimplex.δ j).app (op ⦋d⦌) ψ) a ≠ j := fun a => Fin.succAbove_ne _ _
    by_cases h1' : ∀ a, ((stdSimplex.δ j).app (op ⦋d⦌) ψ) a ≠ (Fin.last n).succ
    · rw [dif_pos h1']; exact hH_const _ _ _ h1' j (Fin.ne_of_lt (lt_trans hj Fin.castSucc_lt_succ)) hj'
    · by_cases h2' : ∀ a, ((stdSimplex.δ j).app (op ⦋d⦌) ψ) a ≠ (Fin.last n).castSucc
      · rw [dif_neg h1', dif_pos h2']; exact hf_const _ _ h2' j (Fin.ne_of_lt hj) hj'
      · rw [dif_neg h1', dif_neg h2']
  · intro j hj; have := j.2; have : n + 1 < j.1 := hj; omega

/-- **Combinatorial characterization of `kanPi`:** in a Kan complex, `kanPiMk f = kanPiMk g`
if and only if there exists `PtSimplex.RelStruct f g (Fin.last n)`. -/
theorem kanPiMk_eq_iff {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n : ℕ}
    {f g : X.PtSimplex n x₀} :
    kanPiMk f = kanPiMk g ↔ Nonempty (PtSimplex.RelStruct f g (Fin.last n)) := by
  refine ⟨fun h => ?_, fun ⟨r⟩ => kanPiMk_eq_of_relStruct_last r⟩
  have heqv := Quot.eq.mp h; clear h
  induction heqv with
  | rel _ _ hrel => exact homotopy_to_relStruct_last hrel.some
  | refl x => exact ⟨PtSimplex.RelStruct.refl x (Fin.last n)⟩
  | symm _ _ _ ih => exact relStruct_last_symm ih.some
  | trans _ _ _ _ _ ih1 ih2 => exact relStruct_last_trans ih1.some ih2.some

/-! ### 3. Degree `0`: Equivalence with `SSet.π₀` -/

/-- Canonical equivalence `kanPi X x₀ 0 ≃ SSet.π₀ X` for any Kan complex `X`. -/
def kanPiZeroEquiv (X : SSet.{0}) [KanComplex X] (x₀ : X _⦋0⦌) : kanPi X x₀ 0 ≃ π₀ X where
  toFun := Quot.lift (fun f => π₀.mk (SSet.yonedaEquiv f.map)) fun f g ⟨H⟩ => by
    obtain ⟨r⟩ := homotopy_to_relStruct_last H
    exact (π₀.sound (Edge.mk (SSet.yonedaEquiv r.map)
      (by simpa [stdSimplex.yonedaEquiv_δ_comp] using congrArg SSet.yonedaEquiv r.δ_succ_map)
      (by simpa [stdSimplex.yonedaEquiv_δ_comp] using congrArg SSet.yonedaEquiv r.δ_castSucc_map))).symm
  invFun := π₀.lift (fun x => kanPiMk (ptSimplexZero x₀ x)) fun x y e =>
    (kanPiMk_eq_of_relStruct_last (f := ptSimplexZero x₀ y) (g := ptSimplexZero x₀ x)
      { map := SSet.yonedaEquiv.symm e.edge
        δ_castSucc_map := SSet.yonedaEquiv.injective (by rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact e.tgt_eq.trans (Equiv.apply_symm_apply _ _).symm)
        δ_succ_map := SSet.yonedaEquiv.injective (by rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact e.src_eq.trans (Equiv.apply_symm_apply _ _).symm)
        δ_map_of_lt := fun j hj => by fin_cases j <;> simp at hj
        δ_map_of_gt := fun j hj => by fin_cases j <;> simp at hj }).symm
  left_inv c := Quot.inductionOn c fun f => congrArg kanPiMk (RelativeMorphism.ext (by simp [ptSimplexZero]))
  right_inv c := by induction c with | mk x => change π₀.mk (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) = _; rw [Equiv.apply_symm_apply]

/-! ### 4. Horn-Composition `Group` Structure on `kanPi X x₀ (n + 1)` -/
section GroupStructure
variable {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌}

/-- Fill a horn `Λ[n + r + 2, n + k]` whose faces `< n` are `const x₀` and whose remaining
faces `a ≠ k` are pointed `(n + r + 1)`-simplices; the missing face is also a pointed simplex. -/
lemma exists_ptHorn_fill {n r : ℕ} (k : Fin (r + 3))
    (g : ∀ (a : Fin (r + 3)), a ≠ k → X.PtSimplex (n + r + 1) x₀) :
    ∃ (W : Δ[n + r + 2] ⟶ X) (fk : X.PtSimplex (n + r + 1) x₀),
      (∀ j : Fin (n + r + 3), j.1 < n → stdSimplex.δ j ≫ W = SSet.const x₀) ∧
      (∀ (a : Fin (r + 3)) (ha : a ≠ k), stdSimplex.δ (⟨n + a.1, by omega⟩ : Fin (n + r + 3)) ≫ W = (g a ha).map) ∧
      stdSimplex.δ (⟨n + k.1, by omega⟩ : Fin (n + r + 3)) ≫ W = fk.map := by
  obtain ⟨W, hWlt, hWeq⟩ := fillLastHorn (n := n) (r := r) k (fun a ha => (g a ha).map)
    (fun a ha j _ => PtSimplex.δ_map (g a ha) j) (fun a b ha hb _ => (PtSimplex.δ_map (g a ha) _).trans (PtSimplex.δ_map (g b hb) _).symm)
  obtain ⟨hMlt, hMa⟩ := missingFace_eq (n := n) (r := r) k W hWlt (fun a ha => (g a ha).map) hWeq
  refine ⟨W, ptSimplexOfFaces (stdSimplex.δ (⟨n + k.1, by omega⟩ : Fin (n + r + 3)) ≫ W) (fun j => ?_), hWlt, hWeq, rfl⟩
  by_cases hj : j.1 < n
  · exact hMlt j hj
  · have h2 := hMa ⟨j.1 - n, by omega⟩
    rw [show (⟨n + (j.1 - n), by omega⟩ : Fin (n + r + 2)) = j from Fin.ext (by dsimp; omega)] at h2
    rw [h2]; split_ifs <;> exact PtSimplex.δ_map _ _

lemma exists_mulStruct {n : ℕ} (f g : X.PtSimplex (n + 1) x₀) :
    ∃ fg : X.PtSimplex (n + 1) x₀, Nonempty (PtSimplex.MulStruct f g fg (Fin.last n)) := by
  obtain ⟨W, fg, hlt, heq, hfg⟩ := exists_ptHorn_fill (n := n) (r := 0) (X := X) (x₀ := x₀) 1 (fun a _ => if a = 0 then g else f)
  exact ⟨fg, ⟨⟨W, heq 0 (by decide), hfg, heq 2 (by decide), fun j hj => hlt j hj,
    fun j hj => by have := j.2; have : n + 2 < j.1 := hj; omega⟩⟩⟩

lemma exists_mulStruct_left_inv {n : ℕ} (g : X.PtSimplex (n + 1) x₀) :
    ∃ f : X.PtSimplex (n + 1) x₀, Nonempty (PtSimplex.MulStruct f g .const (Fin.last n)) := by
  obtain ⟨W, f, hlt, heq, hf⟩ := exists_ptHorn_fill (n := n) (r := 0) (X := X) (x₀ := x₀) 2 (fun a _ => if a = 0 then g else RelativeMorphism.const)
  exact ⟨f, ⟨⟨W, heq 0 (by decide), heq 1 (by decide), hf, fun j hj => hlt j hj,
    fun j hj => by have := j.2; have : n + 2 < j.1 := hj; omega⟩⟩⟩

lemma mulStruct_tetra_B {n : ℕ} {a₀ a₁ a₂ b₁ b₂ c₂ : X.PtSimplex (n + 1) x₀}
    (hA : PtSimplex.MulStruct a₂ a₀ a₁ (Fin.last n)) (hC : PtSimplex.MulStruct c₂ a₁ b₁ (Fin.last n))
    (hD : PtSimplex.MulStruct c₂ a₂ b₂ (Fin.last n)) : Nonempty (PtSimplex.MulStruct b₂ a₀ b₁ (Fin.last n)) := by
  let gfn : ∀ (a : Fin 4), a ≠ 1 → (Δ[n + 2] ⟶ X) := fun a _ => if a = 0 then hA.map else if a = 2 then hC.map else hD.map
  obtain ⟨W, hWlt, hWeq⟩ := fillLastHorn (n := n) (r := 1) (1 : Fin 4) gfn
    (fun a _ j hj => by dsimp only [gfn]; split_ifs <;> [exact hA.δ_map_of_lt j hj; exact hC.δ_map_of_lt j hj; exact hD.δ_map_of_lt j hj])
    (fun a b ha hb hab => by
      fin_cases a <;> fin_cases b <;> try (simp at hab ha hb; done)
      · exact hA.δ_succ_castSucc_map.trans hC.δ_castSucc_castSucc_map.symm
      · exact hA.δ_succ_succ_map.trans hD.δ_castSucc_castSucc_map.symm
      · exact hC.δ_succ_succ_map.trans hD.δ_succ_succ_map.symm)
  obtain ⟨hMlt, hMa⟩ := missingFace_eq (n := n) (r := 1) 1 W hWlt gfn hWeq
  exact ⟨⟨stdSimplex.δ (⟨n + 1, by omega⟩ : Fin (n + 4)) ≫ W,
    by simpa [gfn, Fin.last] using (hMa 0).trans hA.δ_castSucc_castSucc_map,
    by simpa [gfn, Fin.last] using (hMa 1).trans hC.δ_succ_castSucc_map,
    by simpa [gfn, Fin.last] using (hMa 2).trans hD.δ_succ_castSucc_map,
    fun j hj => hMlt j hj, fun j hj => by have := j.2; have : n + 2 < j.1 := hj; omega⟩⟩

lemma mulStruct_tetra_C {n : ℕ} {a₀ a₁ a₂ b₁ b₂ c₂ : X.PtSimplex (n + 1) x₀}
    (hA : PtSimplex.MulStruct a₂ a₀ a₁ (Fin.last n)) (hB : PtSimplex.MulStruct b₂ a₀ b₁ (Fin.last n))
    (hD : PtSimplex.MulStruct c₂ a₂ b₂ (Fin.last n)) : Nonempty (PtSimplex.MulStruct c₂ a₁ b₁ (Fin.last n)) := by
  let gfn : ∀ (a : Fin 4), a ≠ 2 → (Δ[n + 2] ⟶ X) := fun a _ => if a = 0 then hA.map else if a = 1 then hB.map else hD.map
  obtain ⟨W, hWlt, hWeq⟩ := fillLastHorn (n := n) (r := 1) (2 : Fin 4) gfn
    (fun a _ j hj => by dsimp only [gfn]; split_ifs <;> [exact hA.δ_map_of_lt j hj; exact hB.δ_map_of_lt j hj; exact hD.δ_map_of_lt j hj])
    (fun a b ha hb hab => by
      fin_cases a <;> fin_cases b <;> try (simp at hab ha hb; done)
      · exact hA.δ_castSucc_castSucc_map.trans hB.δ_castSucc_castSucc_map.symm
      · exact hA.δ_succ_succ_map.trans hD.δ_castSucc_castSucc_map.symm
      · exact hB.δ_succ_succ_map.trans hD.δ_succ_castSucc_map.symm)
  obtain ⟨hMlt, hMa⟩ := missingFace_eq (n := n) (r := 1) 2 W hWlt gfn hWeq
  exact ⟨⟨stdSimplex.δ (⟨n + 2, by omega⟩ : Fin (n + 4)) ≫ W,
    by simpa [gfn, Fin.last] using (hMa 0).trans hA.δ_succ_castSucc_map,
    by simpa [gfn, Fin.last] using (hMa 1).trans hB.δ_succ_castSucc_map,
    by simpa [gfn, Fin.last] using (hMa 2).trans hD.δ_succ_succ_map,
    fun j hj => hMlt j hj, fun j hj => by have := j.2; have : n + 2 < j.1 := hj; omega⟩⟩

lemma mulStruct_const_left_iff_relStruct {n : ℕ} {u v : X.PtSimplex (n + 1) x₀} :
    Nonempty (PtSimplex.MulStruct .const u v (Fin.last n)) ↔ Nonempty (PtSimplex.RelStruct u v (Fin.last (n + 1))) := by
  refine ⟨fun ⟨m⟩ => ?_, fun ⟨r⟩ => ?_⟩
  · obtain ⟨b⟩ := mulStruct_tetra_B (PtSimplex.MulStruct.mulOne u (Fin.last n)) m (PtSimplex.MulStruct.oneMul u (Fin.last n))
    exact relStruct_last_symm (PtSimplex.relStructSuccEquivMulStruct.symm b)
  · obtain ⟨r'⟩ := relStruct_last_symm r
    exact mulStruct_tetra_C (PtSimplex.MulStruct.mulOne u (Fin.last n))
      (PtSimplex.relStructSuccEquivMulStruct r') (PtSimplex.MulStruct.oneMul u (Fin.last n))

lemma mulStruct_unique {n : ℕ} {f g fg₁ fg₂ : X.PtSimplex (n + 1) x₀}
    (m₁ : PtSimplex.MulStruct f g fg₁ (Fin.last n)) (m₂ : PtSimplex.MulStruct f g fg₂ (Fin.last n)) : kanPiMk fg₁ = kanPiMk fg₂ := by
  obtain ⟨c⟩ := mulStruct_tetra_C m₁ m₂ (PtSimplex.MulStruct.oneMul f (Fin.last n))
  exact kanPiMk_eq_iff.mpr (mulStruct_const_left_iff_relStruct.mp ⟨c⟩)

lemma mulStruct_congr_left {n : ℕ} {f₁ f₂ g fg : X.PtSimplex (n + 1) x₀}
    (hf : kanPiMk f₁ = kanPiMk f₂) (m : PtSimplex.MulStruct f₁ g fg (Fin.last n)) : Nonempty (PtSimplex.MulStruct f₂ g fg (Fin.last n)) := by
  obtain ⟨d⟩ := mulStruct_const_left_iff_relStruct.mpr (kanPiMk_eq_iff.mp hf)
  exact mulStruct_tetra_B m (PtSimplex.MulStruct.oneMul fg (Fin.last n)) d

lemma mulStruct_congr_right {n : ℕ} {f g₁ g₂ fg : X.PtSimplex (n + 1) x₀}
    (hg : kanPiMk g₁ = kanPiMk g₂) (m : PtSimplex.MulStruct f g₁ fg (Fin.last n)) : Nonempty (PtSimplex.MulStruct f g₂ fg (Fin.last n)) := by
  obtain ⟨r⟩ := relStruct_last_symm (kanPiMk_eq_iff.mp hg).some; obtain ⟨fg', ⟨m'⟩⟩ := exists_mulStruct f g₂
  obtain ⟨b⟩ := mulStruct_tetra_B (PtSimplex.relStructSuccEquivMulStruct r) m' m
  obtain ⟨c⟩ := mulStruct_const_left_iff_relStruct.mpr (kanPiMk_eq_iff.mp (kanPiMk_eq_of_relStruct_last (PtSimplex.relStructSuccEquivMulStruct.symm b)))
  exact mulStruct_tetra_B m' c (PtSimplex.MulStruct.oneMul f (Fin.last n))

/-- Kan horn-composition multiplication on `kanPi X x₀ (n + 1)`. -/
def kanPiMul {n : ℕ} : kanPi X x₀ (n + 1) → kanPi X x₀ (n + 1) → kanPi X x₀ (n + 1) :=
  Quot.lift₂ (fun f g => kanPiMk (exists_mulStruct f g).choose)
    (fun f g₁ g₂ ⟨H⟩ => mulStruct_unique (mulStruct_congr_right H.eq (exists_mulStruct f g₁).choose_spec.some).some (exists_mulStruct f g₂).choose_spec.some)
    (fun f₁ f₂ g ⟨H⟩ => mulStruct_unique (mulStruct_congr_left H.eq (exists_mulStruct f₁ g).choose_spec.some).some (exists_mulStruct f₂ g).choose_spec.some)

lemma kanPiMul_eq_of_mulStruct {n : ℕ} {f g fg : X.PtSimplex (n + 1) x₀}
    (m : PtSimplex.MulStruct f g fg (Fin.last n)) : kanPiMul (kanPiMk f) (kanPiMk g) = kanPiMk fg :=
  mulStruct_unique (exists_mulStruct f g).choose_spec.some m

/-- Genuine Kan horn-composition `Group` instance on `kanPi X x₀ (n + 1)`. -/
instance instGroupKanPi (n : ℕ) : Group (kanPi X x₀ (n + 1)) where
  mul := kanPiMul; one := kanPiMk RelativeMorphism.const
  inv := Quot.lift (fun g => kanPiMk (exists_mulStruct_left_inv g).choose) fun g₁ g₂ ⟨H⟩ => by
    let f₁ := (exists_mulStruct_left_inv g₁).choose; let f₂ := (exists_mulStruct_left_inv g₂).choose
    obtain ⟨m₁⟩ := (exists_mulStruct_left_inv g₁).choose_spec; obtain ⟨m₂⟩ := (exists_mulStruct_left_inv g₂).choose_spec
    obtain ⟨m₁'⟩ := mulStruct_congr_right H.eq m₁; obtain ⟨h, ⟨mh⟩⟩ := exists_mulStruct_left_inv f₂
    obtain ⟨b₁⟩ := mulStruct_tetra_B m₂ (PtSimplex.MulStruct.mulOne h (Fin.last n)) mh
    obtain ⟨mh'⟩ := mulStruct_congr_left (kanPiMk_eq_iff.mpr (mulStruct_const_left_iff_relStruct.mp ⟨b₁⟩)).symm mh
    obtain ⟨b₂⟩ := mulStruct_tetra_B mh' (PtSimplex.MulStruct.mulOne f₁ (Fin.last n)) m₁'
    exact (kanPiMk_eq_iff.mpr (mulStruct_const_left_iff_relStruct.mp ⟨b₂⟩)).symm
  mul_assoc a b c := Quot.inductionOn a fun f => Quot.inductionOn b fun g => Quot.inductionOn c fun h => by
    obtain ⟨gh, ⟨mA⟩⟩ := exists_mulStruct g h; obtain ⟨fg, ⟨mD⟩⟩ := exists_mulStruct f g
    obtain ⟨fgh, ⟨mC⟩⟩ := exists_mulStruct f gh; obtain ⟨mB⟩ := mulStruct_tetra_B mA mC mD
    change kanPiMul (kanPiMul (kanPiMk f) (kanPiMk g)) (kanPiMk h) = kanPiMul (kanPiMk f) (kanPiMul (kanPiMk g) (kanPiMk h))
    rw [kanPiMul_eq_of_mulStruct mD, kanPiMul_eq_of_mulStruct mA, kanPiMul_eq_of_mulStruct mB, kanPiMul_eq_of_mulStruct mC]
  one_mul a := Quot.inductionOn a fun f => kanPiMul_eq_of_mulStruct (PtSimplex.MulStruct.oneMul f (Fin.last n))
  mul_one a := Quot.inductionOn a fun f => kanPiMul_eq_of_mulStruct (PtSimplex.MulStruct.mulOne f (Fin.last n))
  inv_mul_cancel a := Quot.inductionOn a fun g => kanPiMul_eq_of_mulStruct (exists_mulStruct_left_inv g).choose_spec.some

lemma kanPi_mul_eq_of_mulStruct {n : ℕ} {f g fg : X.PtSimplex (n + 1) x₀}
    (m : PtSimplex.MulStruct f g fg (Fin.last n)) : kanPiMk f * kanPiMk g = kanPiMk fg := kanPiMul_eq_of_mulStruct m
lemma kanPi_one_eq {n : ℕ} : (1 : kanPi X x₀ (n + 1)) = kanPiMk RelativeMorphism.const := rfl

end GroupStructure

end SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
