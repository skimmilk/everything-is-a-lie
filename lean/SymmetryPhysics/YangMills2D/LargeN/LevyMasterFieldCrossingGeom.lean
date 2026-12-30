/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.GeneralMakeenkoMigdal
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldInvariances

/-!
# Geometry & Gauge-Reduction Lemmas for a 4-Face Simple Crossing with External Faces

Provides the external path algebra around the fixed 4-edge simple crossing graph with `m`
additional independent external faces attached at its four corners, the `Fin (4 + m)`
coordinate/measure-splitting helpers, and the gauge-invariance reduction lemmas needed to apply
`GeneralMakeenkoMigdal.uN_crossing_leibniz_fierz` (loops are evaluated on explicit edge variables
at the four crossing edges and independent face variables on the `m` external faces):
1. `ExtStep`, `IsExtPath`, `evalExtPath`, `extPathToWord`: external path syntax, validity,
   holonomy evaluation, and translation to `FaceWord (4 + m)`.
2. `evalExtPath_eq_wordEval`: telescopic gauge-invariance reduction of any valid external path.
3. `measurePreserving_fin_append_uN`, `uN_crossing_eval_eq`: measure-preserving `Fin.append`
   splitting and Fubini/Haar-invariance reduction of the crossing integral.
4. `deriv_uNMultiWordExpect_eq_laplacian`: coordinate derivative of `uNMultiWordExpect` in terms of
   the group Laplacian `uNGroupLaplacian`.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.GeneralMakeenkoMigdal

noncomputable section

/-! ### 1. External Planar-Graph Paths around a Simple 4-Face Crossing -/

/-- Oriented step in the external graph of a simple 4-face crossing with `m` additional external
faces: either one of the 4 boundary arcs `arcStep i fwd` (from vertex `i` to `i + 1` mod 4 if
`fwd = true`, or reverse if `fwd = false`), or an external face lasso `lassoStep k fwd` attached at
vertex `base k : Fin 4`. -/
inductive ExtStep (m : ℕ) where
  | arcStep (i : Fin 4) (fwd : Bool)
  | lassoStep (k : Fin m) (fwd : Bool)
  deriving DecidableEq

/-- Next vertex cyclic shift on `Fin 4`: `0 → 1 → 2 → 3 → 0`. -/
def fin4Next (i : Fin 4) : Fin 4 :=
  ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩

/-- Start vertex of an external step. -/
def extStepSrc {m : ℕ} (base : Fin m → Fin 4) : ExtStep m → Fin 4
  | .arcStep i true => i
  | .arcStep i false => fin4Next i
  | .lassoStep k _ => base k

/-- End vertex of an external step. -/
def extStepDst {m : ℕ} (base : Fin m → Fin 4) : ExtStep m → Fin 4
  | .arcStep i true => fin4Next i
  | .arcStep i false => i
  | .lassoStep k _ => base k

/-- Valid oriented path in the external graph from vertex `a` to vertex `b`. -/
def IsExtPath {m : ℕ} (base : Fin m → Fin 4) : Fin 4 → Fin 4 → List (ExtStep m) → Prop
  | a, b, [] => a = b
  | a, b, s :: p => extStepSrc base s = a ∧ IsExtPath base (extStepDst base s) b p

/-- Holonomy of an external path given the 4 boundary arcs `arc : Fin 4 → G` and `m` external face
lassos `extFace : Fin m → G`. -/
def evalExtPath {G : Type*} [Group G] {m : ℕ} (arc : Fin 4 → G) (extFace : Fin m → G) :
    List (ExtStep m) → G
  | [] => 1
  | .arcStep i true :: p => arc i * evalExtPath arc extFace p
  | .arcStep i false :: p => (arc i)⁻¹ * evalExtPath arc extFace p
  | .lassoStep k true :: p => extFace k * evalExtPath arc extFace p
  | .lassoStep k false :: p => (extFace k)⁻¹ * evalExtPath arc extFace p

/-- Face word in `FaceWord (4 + m)` corresponding to an external path `p`. -/
def extPathToWord {m : ℕ} : List (ExtStep m) → FaceWord (4 + m)
  | [] => []
  | .arcStep i fwd :: p => (Fin.castAdd m i, fwd) :: extPathToWord p
  | .lassoStep k fwd :: p => (Fin.natAdd 4 k, fwd) :: extPathToWord p

/-- Telescopic gauge-invariance reduction: under `arc i = (e i)⁻¹ * h i * e (fin4Next i)` and
`extFace k = (e (base k))⁻¹ * U k * e (base k)`, any valid path `p` from `a` to `b` satisfies
`e a * evalExtPath arc extFace p * (e b)⁻¹ = wordEval (Fin.append h U) (extPathToWord p)`. -/
theorem evalExtPath_eq_wordEval {G : Type*} [Group G] {m : ℕ} (base : Fin m → Fin 4)
    (e h : Fin 4 → G) (U : Fin m → G) :
    ∀ {a b : Fin 4} (p : List (ExtStep m)), IsExtPath base a b p →
      e a * evalExtPath (fun i => (e i)⁻¹ * h i * e (fin4Next i))
        (fun k => (e (base k))⁻¹ * U k * e (base k)) p * (e b)⁻¹ =
      wordEval (Fin.append h U) (extPathToWord p)
  | a, b, [], hab => by
    subst hab; simp [evalExtPath, extPathToWord, wordEval_nil]
  | a, b, s :: p, ⟨hsrc, hp⟩ => by
    let arc : Fin 4 → G := fun i => (e i)⁻¹ * h i * e (fin4Next i)
    let extF : Fin m → G := fun k => (e (base k))⁻¹ * U k * e (base k)
    have ih : e (extStepDst base s) * evalExtPath arc extF p * (e b)⁻¹ =
        wordEval (Fin.append h U) (extPathToWord p) :=
      evalExtPath_eq_wordEval base e h U p hp
    cases s with
    | arcStep i fwd =>
      cases fwd
      · dsimp only [extStepSrc, extStepDst] at hsrc ih
        subst hsrc
        simp only [evalExtPath, extPathToWord, wordEval_cons, stepEval, Bool.false_eq_true,
          ↓reduceIte, Fin.append_left]
        change e (fin4Next i) * ((arc i)⁻¹ * evalExtPath arc extF p) * (e b)⁻¹ = _
        have hstep : e (fin4Next i) * ((arc i)⁻¹ * evalExtPath arc extF p) * (e b)⁻¹ =
            (h i)⁻¹ * (e i * evalExtPath arc extF p * (e b)⁻¹) := by
          dsimp only [arc]; group
        rw [hstep, ih]
      · dsimp only [extStepSrc, extStepDst] at hsrc ih
        subst hsrc
        simp only [evalExtPath, extPathToWord, wordEval_cons, stepEval, ↓reduceIte, Fin.append_left]
        change e i * (arc i * evalExtPath arc extF p) * (e b)⁻¹ = _
        have hstep : e i * (arc i * evalExtPath arc extF p) * (e b)⁻¹ =
            h i * (e (fin4Next i) * evalExtPath arc extF p * (e b)⁻¹) := by
          dsimp only [arc]; group
        rw [hstep, ih]
    | lassoStep k fwd =>
      cases fwd
      · dsimp only [extStepSrc, extStepDst] at hsrc ih
        subst hsrc
        simp only [evalExtPath, extPathToWord, wordEval_cons, stepEval, Bool.false_eq_true,
          ↓reduceIte, Fin.append_right]
        change e (base k) * ((extF k)⁻¹ * evalExtPath arc extF p) * (e b)⁻¹ = _
        have hstep : e (base k) * ((extF k)⁻¹ * evalExtPath arc extF p) * (e b)⁻¹ =
            (U k)⁻¹ * (e (base k) * evalExtPath arc extF p * (e b)⁻¹) := by
          dsimp only [extF]; group
        rw [hstep, ih]
      · dsimp only [extStepSrc, extStepDst] at hsrc ih
        subst hsrc
        simp only [evalExtPath, extPathToWord, wordEval_cons, stepEval, ↓reduceIte, Fin.append_right]
        change e (base k) * (extF k * evalExtPath arc extF p) * (e b)⁻¹ = _
        have hstep : e (base k) * (extF k * evalExtPath arc extF p) * (e b)⁻¹ =
            U k * (e (base k) * evalExtPath arc extF p * (e b)⁻¹) := by
          dsimp only [extF]; group
        rw [hstep, ih]

/-! ### 2. `Fin (4 + m)` Coordinate and Product Helpers -/

lemma fin_castAdd_zero (m : ℕ) : Fin.castAdd m (0 : Fin 4) = (0 : Fin (4 + m)) :=
  Fin.ext (by simp)

lemma fin_castAdd_one (m : ℕ) : Fin.castAdd m (1 : Fin 4) = (1 : Fin (4 + m)) :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 4 + m)])

lemma fin_castAdd_two (m : ℕ) : Fin.castAdd m (2 : Fin 4) = (2 : Fin (4 + m)) :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 4 + m)])

lemma fin_castAdd_three (m : ℕ) : Fin.castAdd m (3 : Fin 4) = (3 : Fin (4 + m)) :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + m)])

lemma fin_append_zero {α : Type*} {m : ℕ} (a₀ a₁ a₂ a₃ : α) (s : Fin m → α) :
    Fin.append ![a₀, a₁, a₂, a₃] s 0 = a₀ := by
  rw [← fin_castAdd_zero, Fin.append_left]; rfl

lemma fin_append_one {α : Type*} {m : ℕ} (a₀ a₁ a₂ a₃ : α) (s : Fin m → α) :
    Fin.append ![a₀, a₁, a₂, a₃] s 1 = a₁ := by
  rw [← fin_castAdd_one, Fin.append_left]; rfl

lemma fin_append_two {α : Type*} {m : ℕ} (a₀ a₁ a₂ a₃ : α) (s : Fin m → α) :
    Fin.append ![a₀, a₁, a₂, a₃] s 2 = a₂ := by
  rw [← fin_castAdd_two, Fin.append_left]; rfl

lemma fin_append_three {α : Type*} {m : ℕ} (a₀ a₁ a₂ a₃ : α) (s : Fin m → α) :
    Fin.append ![a₀, a₁, a₂, a₃] s 3 = a₃ := by
  rw [← fin_castAdd_three, Fin.append_left]; rfl

/-- Abstract splitting of a product over `Fin (4 + m)`. -/
lemma prod_fin_four_add_split {m : ℕ} (g : Fin (4 + m) → ℂ) :
    ∏ c : Fin (4 + m), g c =
      g 0 * g 1 * g 2 * g 3 * ∏ k : Fin m, g (Fin.natAdd 4 k) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_four]
  simp only [fin_castAdd_zero, fin_castAdd_one, fin_castAdd_two, fin_castAdd_three]

/-- Abstract splitting of an erased product over `Fin (4 + m)` at one of the first 4 indices. -/
lemma prod_fin_four_add_erase {m : ℕ} (g : Fin (4 + m) → ℂ) (i : Fin 4) (v : ℂ) :
    (∏ c ∈ Finset.univ.erase (Fin.castAdd m i), g c) * v =
      (match i with
      | ⟨0, _⟩ => v * g 1 * g 2 * g 3
      | ⟨1, _⟩ => g 0 * v * g 2 * g 3
      | ⟨2, _⟩ => g 0 * g 1 * v * g 3
      | ⟨3, _⟩ => g 0 * g 1 * g 2 * v) *
        ∏ k : Fin m, g (Fin.natAdd 4 k) := by
  have hsplit : ∏ c : Fin (4 + m), (if c = Fin.castAdd m i then v else g c) =
      (∏ c ∈ Finset.univ.erase (Fin.castAdd m i), g c) * v := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.castAdd m i)), if_pos rfl, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc)
  rw [← hsplit, Fin.prod_univ_add, Fin.prod_univ_four]
  have hnat (k : Fin m) : Fin.natAdd 4 k ≠ Fin.castAdd m i := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  have hR : ∏ k : Fin m, (if Fin.natAdd 4 k = Fin.castAdd m i then v else g (Fin.natAdd 4 k)) =
      ∏ k : Fin m, g (Fin.natAdd 4 k) :=
    Finset.prod_congr rfl fun k _ => if_neg (hnat k)
  rw [hR]; congr 1
  have hne : ∀ a b : Fin 4, (Fin.castAdd m a = Fin.castAdd m b) ↔ a = b := fun a b =>
    (Fin.castAdd_injective _ _).eq_iff
  fin_cases i <;>
    (simp only [hne];
     simp [Fin.ext_iff, fin_castAdd_zero, fin_castAdd_one, fin_castAdd_two, fin_castAdd_three])

/-! ### 3. Crossing Integral Gauge-Reduction Lemma -/

/-- Accessor for the four crossing edges `EdgeConfig G` indexed by `Fin 4`. -/
def edgeAt {G : Type*} (e : EdgeConfig G) : Fin 4 → G
  | ⟨0, _⟩ => e.1
  | ⟨1, _⟩ => e.2.1
  | ⟨2, _⟩ => e.2.2.1
  | ⟨3, _⟩ => e.2.2.2

lemma continuous_edgeAt {N : ℕ} (i : Fin 4) :
    Continuous fun e : EdgeConfig (CompactU N) => edgeAt e i := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

lemma continuous_fin_append_uN {N m : ℕ} :
    Continuous fun p : (Fin 4 → CompactU N) × (Fin m → CompactU N) => Fin.append p.1 p.2 := by
  refine continuous_pi fun c => Fin.addCases (fun i => ?_) (fun k => ?_) c
  · have h : (fun p : (Fin 4 → CompactU N) × (Fin m → CompactU N) =>
        Fin.append p.1 p.2 (Fin.castAdd m i)) = fun p => p.1 i :=
      funext fun p => Fin.append_left _ _ i
    rw [h]; exact (continuous_apply i).comp continuous_fst
  · have h : (fun p : (Fin 4 → CompactU N) × (Fin m → CompactU N) =>
        Fin.append p.1 p.2 (Fin.natAdd 4 k)) = fun p => p.2 k :=
      funext fun p => Fin.append_right _ _ k
    rw [h]; exact (continuous_apply k).comp continuous_snd

private lemma measurePreserving_uN_left_right_mul {N : ℕ} (hN : 1 ≤ N) (g₁ g₂ : CompactU N) :
    MeasurePreserving (fun X : CompactU N => g₁ * X * g₂) (uNHaarMeasure N) (uNHaarMeasure N) := by
  have : NeZero N := ⟨by omega⟩
  have h1 : MeasurePreserving (fun X : CompactU N => g₁ * X) (uNHaarMeasure N) (uNHaarMeasure N) :=
    measurePreserving_mul_left (uNHaarMeasure N) g₁
  have h2 : MeasurePreserving (fun X : CompactU N => X * g₂) (uNHaarMeasure N) (uNHaarMeasure N) :=
    measurePreserving_mul_right (uNHaarMeasure N) g₂
  exact h2.comp h1

private lemma measurePreserving_fin_append_pi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    ∀ m : ℕ, MeasurePreserving (fun q : (Fin k → α) × (Fin m → α) => Fin.append q.1 q.2)
      ((Measure.pi fun _ : Fin k => μ).prod (Measure.pi fun _ : Fin m => μ))
      (Measure.pi fun _ : Fin (k + m) => μ)
  | 0 => by
    have heq : (fun q : (Fin k → α) × (Fin 0 → α) => Fin.append q.1 q.2) = Prod.fst := by
      funext q c
      change Fin.append q.1 q.2 (Fin.castAdd 0 c) = q.1 c
      exact Fin.append_left q.1 q.2 c
    rw [heq]
    exact MeasureTheory.measurePreserving_fst
  | m + 1 => by
    have ih := measurePreserving_fin_append_pi μ k m
    let μk : Measure (Fin k → α) := Measure.pi fun _ : Fin k => μ
    let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m => μ
    let μm1 : Measure (Fin (m + 1) → α) := Measure.pi fun _ : Fin (m + 1) => μ
    let μkm : Measure (Fin (k + m) → α) := Measure.pi fun _ : Fin (k + m) => μ
    let μkm1 : Measure (Fin (k + m + 1) → α) := Measure.pi fun _ : Fin (k + m + 1) => μ
    have hsplit : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m))
        μm1 (μ.prod μm) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)
    have hjoin : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + m + 1) => α) (Fin.last (k + m))).symm
        (μ.prod μkm) μkm1 :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + m + 1) => μ) (Fin.last (k + m))).symm
    have hstep1 : MeasurePreserving
        (fun q : (Fin k → α) × (Fin (m + 1) → α) =>
          (q.1, MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m) q.2))
        (μk.prod μm1) (μk.prod (μ.prod μm)) :=
      (MeasurePreserving.id μk).prod hsplit
    have hstep2 : MeasurePreserving
        (fun p : (Fin k → α) × (α × (Fin m → α)) => (p.2.1, (p.1, p.2.2)))
        (μk.prod (μ.prod μm)) (μ.prod (μk.prod μm)) := by
      have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : ((Fin k → α) × α) × (Fin m → α) ≃ᵐ (Fin k → α) × (α × (Fin m → α))).symm
          (μk.prod (μ.prod μm)) ((μk.prod μ).prod μm) :=
        (MeasureTheory.measurePreserving_prodAssoc μk μ μm).symm
      have h2 : MeasurePreserving (Prod.map Prod.swap id) ((μk.prod μ).prod μm) ((μ.prod μk).prod μm) :=
        (MeasureTheory.Measure.measurePreserving_swap (μ := μk) (ν := μ)).prod (MeasurePreserving.id μm)
      have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (α × (Fin k → α)) × (Fin m → α) ≃ᵐ α × ((Fin k → α) × (Fin m → α)))
          ((μ.prod μk).prod μm) (μ.prod (μk.prod μm)) :=
        MeasureTheory.measurePreserving_prodAssoc μ μk μm
      exact h3.comp (h2.comp h1)
    have hstep3 : MeasurePreserving
        (fun p : α × ((Fin k → α) × (Fin m → α)) => (p.1, Fin.append p.2.1 p.2.2))
        (μ.prod (μk.prod μm)) (μ.prod μkm) :=
      (MeasurePreserving.id μ).prod ih
    have hall := hjoin.comp (hstep3.comp (hstep2.comp hstep1))
    have heq : (fun q : (Fin k → α) × (Fin (m + 1) → α) =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + (m + 1)) => α) (Fin.last (k + m))).symm
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m) q.2).1,
            Fin.append q.1 (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m) q.2).2)) =
        fun q => @Fin.append k (m + 1) α q.1 q.2 := by
      funext q c
      refine Fin.addCases (m := k) (n := m + 1) (fun i => ?_) (fun j => ?_) c
      · rw [Fin.append_left]
        have hcast : Fin.castAdd (m + 1) i = (Fin.last (k + m)).succAbove (Fin.castAdd m i) := by
          ext; simp
        rw [hcast]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.append_left]
      · rw [Fin.append_right]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hlast : Fin.natAdd k (Fin.last m) = Fin.last (k + m) := by ext; simp
          rw [hlast]
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.piFinSuccAbove_apply,
            Fin.insertNthEquiv]
        · have hsucc : Fin.natAdd k (Fin.castSucc j') = (Fin.last (k + m)).succAbove (Fin.natAdd k j') := by
            ext; simp
          simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.piFinSuccAbove_apply,
            Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          rw [hsucc, Fin.insertNth_apply_succAbove, Fin.append_right]
          simp [Fin.removeNth]
    exact heq ▸ hall

/-- `Fin.append` is measure-preserving from `uNProductMeasure N 4 × uNProductMeasure N m` to
`uNProductMeasure N (4 + m)`. -/
lemma measurePreserving_fin_append_uN {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    MeasurePreserving (fun q : (Fin 4 → CompactU N) × (Fin m → CompactU N) => Fin.append q.1 q.2)
      ((uNProductMeasure N 4).prod (uNProductMeasure N m)) (uNProductMeasure N (4 + m)) := by
  have : NeZero N := ⟨by omega⟩
  exact measurePreserving_fin_append_pi (uNHaarMeasure N) 4 m

/-- Gauge-invariance reduction of the 4-face crossing integral over `EdgeConfig (CompactU N)` and
`(Fin 4 → CompactU N) × (Fin m → CompactU N)` back to the single product measure
`uNProductMeasure N (4 + m)`. -/
lemma uN_crossing_eval_eq {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (base : Fin m → Fin 4)
    {s : Fin m → ℝ} (hs : ∀ k : Fin m, 0 < s k)
    (K₀ K₁ K₂ K₃ : CompactU N → ℂ) (hK₀ : Continuous K₀) (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂) (hK₃ : Continuous K₃)
    (F : (Fin (4 + m) → CompactU N) → ℂ) (hF : Continuous F) :
    ∫ q : (Fin 4 → CompactU N) × (Fin m → CompactU N),
      (∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (q.2 k)) *
        ∫ e : EdgeConfig (CompactU N),
          (K₀ (e.1 * q.1 0 * e.2.1⁻¹) * K₁ (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
           K₂ (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * K₃ (e.2.2.2 * q.1 3 * e.1⁻¹)) *
          F (Fin.append (fun i : Fin 4 => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
            (fun k : Fin m => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹))
        ∂((uNHaarMeasure N).prod ((uNHaarMeasure N).prod ((uNHaarMeasure N).prod (uNHaarMeasure N))))
      ∂((uNProductMeasure N 4).prod (uNProductMeasure N m)) =
    ∫ U : Fin (4 + m) → CompactU N,
      (K₀ (U 0) * K₁ (U 1) * K₂ (U 2) * K₃ (U 3) *
        ∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (U (Fin.natAdd 4 k))) * F U
      ∂(uNProductMeasure N (4 + m)) := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let μ := uNHaarMeasure N
  let μE : Measure (EdgeConfig (CompactU N)) := μ.prod (μ.prod (μ.prod μ))
  let μQ : Measure ((Fin 4 → CompactU N) × (Fin m → CompactU N)) :=
    (uNProductMeasure N 4).prod (uNProductMeasure N m)
  have hc_conj_h : Continuous fun p : ((Fin 4 → CompactU N) × (Fin m → CompactU N)) × EdgeConfig (CompactU N) =>
      (fun i : Fin 4 => edgeAt p.2 i * p.1.1 i * (edgeAt p.2 (fin4Next i))⁻¹) :=
    continuous_pi fun i => (((continuous_edgeAt i).comp continuous_snd).mul
      ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).mul
      (((continuous_edgeAt (fin4Next i)).comp continuous_snd).inv)
  have hc_conj_U : Continuous fun p : ((Fin 4 → CompactU N) × (Fin m → CompactU N)) × EdgeConfig (CompactU N) =>
      (fun k : Fin m => edgeAt p.2 (base k) * p.1.2 k * (edgeAt p.2 (base k))⁻¹) :=
    continuous_pi fun k => (((continuous_edgeAt (base k)).comp continuous_snd).mul
      ((continuous_apply k).comp (continuous_snd.comp continuous_fst))).mul
      (((continuous_edgeAt (base k)).comp continuous_snd).inv)
  have hc_Ks : Continuous fun q : (Fin 4 → CompactU N) × (Fin m → CompactU N) =>
      ∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (q.2 k) :=
    continuous_finsetProd _ fun k _ => (continuous_uNHeatKernel hN (div_pos (hs k) hNpos)).comp
      ((continuous_apply k).comp continuous_snd)
  have hc_joint : Continuous fun p : ((Fin 4 → CompactU N) × (Fin m → CompactU N)) × EdgeConfig (CompactU N) =>
      (∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (p.1.2 k)) *
        ((K₀ (p.2.1 * p.1.1 0 * p.2.2.1⁻¹) * K₁ (p.2.2.1 * p.1.1 1 * p.2.2.2.1⁻¹) *
          K₂ (p.2.2.2.1 * p.1.1 2 * p.2.2.2.2⁻¹) * K₃ (p.2.2.2.2 * p.1.1 3 * p.2.1⁻¹)) *
          F (Fin.append (fun i : Fin 4 => edgeAt p.2 i * p.1.1 i * (edgeAt p.2 (fin4Next i))⁻¹)
            (fun k : Fin m => edgeAt p.2 (base k) * p.1.2 k * (edgeAt p.2 (base k))⁻¹))) :=
    (hc_Ks.comp continuous_fst).mul
      (((((hK₀.comp (((continuous_edgeAt 0).comp continuous_snd).mul ((continuous_apply 0).comp (continuous_fst.comp continuous_fst)) |>.mul ((continuous_edgeAt 1).comp continuous_snd).inv)).mul
         (hK₁.comp (((continuous_edgeAt 1).comp continuous_snd).mul ((continuous_apply 1).comp (continuous_fst.comp continuous_fst)) |>.mul ((continuous_edgeAt 2).comp continuous_snd).inv))).mul
         (hK₂.comp (((continuous_edgeAt 2).comp continuous_snd).mul ((continuous_apply 2).comp (continuous_fst.comp continuous_fst)) |>.mul ((continuous_edgeAt 3).comp continuous_snd).inv))).mul
         (hK₃.comp (((continuous_edgeAt 3).comp continuous_snd).mul ((continuous_apply 3).comp (continuous_fst.comp continuous_fst)) |>.mul ((continuous_edgeAt 0).comp continuous_snd).inv))).mul
        (hF.comp (continuous_fin_append_uN.comp (hc_conj_h.prodMk hc_conj_U))))
  have hpush : ∫ q, (∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (q.2 k)) *
        ∫ e : EdgeConfig (CompactU N),
          (K₀ (e.1 * q.1 0 * e.2.1⁻¹) * K₁ (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
           K₂ (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * K₃ (e.2.2.2 * q.1 3 * e.1⁻¹)) *
          F (Fin.append (fun i : Fin 4 => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
            (fun k : Fin m => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹)) ∂μE ∂μQ =
      ∫ e : EdgeConfig (CompactU N), ∫ q,
        (∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (q.2 k)) *
          ((K₀ (e.1 * q.1 0 * e.2.1⁻¹) * K₁ (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
            K₂ (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * K₃ (e.2.2.2 * q.1 3 * e.1⁻¹)) *
            F (Fin.append (fun i : Fin 4 => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
              (fun k : Fin m => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹))) ∂μQ ∂μE := by
    simp_rw [← integral_const_mul]
    exact integral_integral_swap (μ := μQ) (ν := μE)
      (hc_joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hinner_e (e : EdgeConfig (CompactU N)) :
      ∫ q, (∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (q.2 k)) *
          ((K₀ (e.1 * q.1 0 * e.2.1⁻¹) * K₁ (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
            K₂ (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * K₃ (e.2.2.2 * q.1 3 * e.1⁻¹)) *
            F (Fin.append (fun i : Fin 4 => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
              (fun k : Fin m => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹))) ∂μQ =
      ∫ U : Fin (4 + m) → CompactU N,
        (K₀ (U 0) * K₁ (U 1) * K₂ (U 2) * K₃ (U 3) *
          ∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (U (Fin.natAdd 4 k))) * F U
        ∂(uNProductMeasure N (4 + m)) := by
    let φ₁ : (Fin 4 → CompactU N) → (Fin 4 → CompactU N) := fun h i => edgeAt e i * h i * (edgeAt e (fin4Next i))⁻¹
    let φ₂ : (Fin m → CompactU N) → (Fin m → CompactU N) := fun U k => edgeAt e (base k) * U k * (edgeAt e (base k))⁻¹
    have hmp₁ : MeasurePreserving φ₁ (uNProductMeasure N 4) (uNProductMeasure N 4) :=
      MeasureTheory.measurePreserving_pi _ _ fun i => measurePreserving_uN_left_right_mul hN (edgeAt e i) (edgeAt e (fin4Next i))⁻¹
    have hmp₂ : MeasurePreserving φ₂ (uNProductMeasure N m) (uNProductMeasure N m) :=
      MeasureTheory.measurePreserving_pi _ _ fun k => measurePreserving_uN_left_right_mul hN (edgeAt e (base k)) (edgeAt e (base k))⁻¹
    have hmpAll : MeasurePreserving (fun q => Fin.append (φ₁ q.1) (φ₂ q.2)) μQ (uNProductMeasure N (4 + m)) :=
      (measurePreserving_fin_append_uN hN m).comp (hmp₁.prod hmp₂)
    have hc_target : Continuous fun U : Fin (4 + m) → CompactU N =>
        (K₀ (U 0) * K₁ (U 1) * K₂ (U 2) * K₃ (U 3) *
          ∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (U (Fin.natAdd 4 k))) * F U :=
      ((((((hK₀.comp (continuous_apply 0)).mul (hK₁.comp (continuous_apply 1))).mul
        (hK₂.comp (continuous_apply 2))).mul (hK₃.comp (continuous_apply 3))).mul
        (continuous_finsetProd _ fun k _ => (continuous_uNHeatKernel hN (div_pos (hs k) hNpos)).comp
          (continuous_apply (Fin.natAdd 4 k)))).mul hF)
    rw [← hmpAll.map_eq, integral_map hmpAll.measurable.aemeasurable hc_target.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have hconj_s (k : Fin m) : uNHeatKernel N (s k / (N : ℝ)) (φ₂ q.2 k) = uNHeatKernel N (s k / (N : ℝ)) (q.2 k) :=
      uNHeatKernel_conj hN (s k / (N : ℝ)) (edgeAt e (base k)) (q.2 k)
    have h0 : Fin.append (φ₁ q.1) (φ₂ q.2) 0 = e.1 * q.1 0 * e.2.1⁻¹ := by
      rw [← fin_castAdd_zero, Fin.append_left]; rfl
    have h1 : Fin.append (φ₁ q.1) (φ₂ q.2) 1 = e.2.1 * q.1 1 * e.2.2.1⁻¹ := by
      rw [← fin_castAdd_one, Fin.append_left]; rfl
    have h2 : Fin.append (φ₁ q.1) (φ₂ q.2) 2 = e.2.2.1 * q.1 2 * e.2.2.2⁻¹ := by
      rw [← fin_castAdd_two, Fin.append_left]; rfl
    have h3 : Fin.append (φ₁ q.1) (φ₂ q.2) 3 = e.2.2.2 * q.1 3 * e.1⁻¹ := by
      rw [← fin_castAdd_three, Fin.append_left]; rfl
    have hk (k : Fin m) : Fin.append (φ₁ q.1) (φ₂ q.2) (Fin.natAdd 4 k) = φ₂ q.2 k := Fin.append_right _ _ k
    simp_rw [h0, h1, h2, h3, hk, hconj_s]; ring
  change ∫ q, (∏ k : Fin m, uNHeatKernel N (s k / (N : ℝ)) (q.2 k)) *
      ∫ e : EdgeConfig (CompactU N), _ ∂μE ∂μQ = _
  rw [hpush]; simp_rw [hinner_e]; simp [μE]

/-- Coordinate derivative of `uNMultiWordExpect` expressed via the group Laplacian
`uNGroupLaplacian` acting on coordinate `c`. -/
lemma deriv_uNMultiWordExpect_eq_laplacian {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) (c : Fin r) :
    deriv (fun a => uNMultiWordExpect N W (Function.update t c a)) (t c) =
      (1 / (N : ℂ)) * ∫ U : Fin r → CompactU N,
        (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) *
          uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c) * uNMultiWord N W U
        ∂(uNProductMeasure N r) := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hAc : 0 < t c / (N : ℝ) := div_pos (ht c) hNpos
  let rest (U : Fin r → CompactU N) : ℂ :=
    (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) * uNMultiWord N W U
  have hrest_cont : Continuous rest :=
    (continuous_finsetProd _ fun i _ =>
      (continuous_uNHeatKernel hN (div_pos (ht i) hNpos)).comp (continuous_apply i)).mul
      (continuous_uNMultiWord W)
  obtain ⟨M, hM⟩ := uN_heatKernel_laplacian_norm_le hN (half_pos hAc)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hrest_cont.continuousOn
  have hd_A : HasDerivAt (fun A => ∫ U : Fin r → CompactU N, uNHeatKernel N A (U c) * rest U ∂(uNProductMeasure N r))
      (∫ U : Fin r → CompactU N, uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c) * rest U ∂(uNProductMeasure N r))
      (t c / (N : ℝ)) :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (t c / (N : ℝ)) (half_pos hAc))
      (Filter.eventually_of_mem (Ioi_mem_nhds hAc) fun s hs =>
        (((continuous_uNHeatKernel hN hs).comp (continuous_apply c)).mul hrest_cont).aestronglyMeasurable)
      ((((continuous_uNHeatKernel hN hAc).comp (continuous_apply c)).mul hrest_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((((continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hAc a).2.1).comp (continuous_apply c)).mul
        hrest_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U s hs => by
        rw [norm_mul]; exact mul_le_mul ((hM s (by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]) (U c)).trans (le_max_left _ _))
          ((hB U (Set.mem_univ U)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      (integrable_const (μ := uNProductMeasure N r) (max M 0 * max B 0))
      (Filter.Eventually.of_forall fun U s hs =>
        (hasDerivAt_uN_heatKernel_eq_laplacian hN (by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]) (U c)).mul_const (rest U))).2
  have hd_tc : HasDerivAt (fun a => ∫ U : Fin r → CompactU N, uNHeatKernel N (a / (N : ℝ)) (U c) * rest U ∂(uNProductMeasure N r))
      ((1 / (N : ℂ)) * ∫ U : Fin r → CompactU N, uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c) * rest U ∂(uNProductMeasure N r))
      (t c) := by
    change HasDerivAt ((fun A => ∫ U, uNHeatKernel N A (U c) * rest U ∂(uNProductMeasure N r)) ∘ (fun a => id a / (N : ℝ))) _ (t c)
    exact (hd_A.scomp (t c) ((hasDerivAt_id (t c)).div_const (N : ℝ))).congr_deriv (by
      change ((1 / (N : ℝ) : ℝ) : ℂ) * _ = _; push_cast; rfl)
  have hd_eq : HasDerivAt (fun a => uNMultiWordExpect N W (Function.update t c a))
      ((1 / (N : ℂ)) * ∫ U : Fin r → CompactU N, uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c) * rest U ∂(uNProductMeasure N r))
      (t c) :=
    hd_tc.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds (ht c)) fun a ha => by
      have hta : ∀ i : Fin r, 0 < Function.update t c a i := fun i => by
        by_cases hi : i = c; · subst hi; simpa using ha
        · rw [Function.update_of_ne hi]; exact ht i
      simp only [uNMultiWordExpect, if_pos hta]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only [rest]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), Function.update_self]
      have her : ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (Function.update t c a i / (N : ℝ)) (U i) =
          ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [her]; ring)
  rw [hd_eq.deriv]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only [rest]; ring)

end
end SymmetryPhysics.YangMills2D.LevyMasterField
