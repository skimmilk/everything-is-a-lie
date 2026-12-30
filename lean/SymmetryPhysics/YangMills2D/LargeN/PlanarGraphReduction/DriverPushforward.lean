/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarGraphReduction.PlanarGraph
import SymmetryPhysics.CompactLie.Classical.UNPSUNHaarWeylIntegration
import SymmetryPhysics.LatticeGauge.SUN.D4TransferKernel
import SymmetryPhysics.LatticeGauge.SU2.D4ReflectionPositivity

/-!
# Driver's Axial-Gauge Spanning-Tree Pushforward Theorem on Compact Lie Groups

Establishes Driver's exact Haar-measure-preserving spanning-tree and triangular-face pushforward
for any graph `Γ : PlanarGraph V E F` equipped with a rooted spanning tree and lower-triangular
face-edge bijection, and any compact topological group `G` equipped with a left-, right-, and
inversion-invariant Borel probability measure `μ`:

1. **Lower-Triangular Haar Preservation (`measurePreserving_lowerTriangular`):**
   any lower-triangular coordinate transformation `Φ H i = L_i(H_{<i}) * H_i^{±1} * R_i(H_{<i})`
   preserves the product Haar measure on `Fin n → G`.
2. **Exact Non-Tree ↔ Face Bijection (`nonTreeFaceEquiv`, `measurePreserving_nonTreeFromFace`,
   `measurePreserving_faceHolonomyFromNonTree`):**
   the triangular map between axial-gauge non-tree edge variables and face holonomies is a
   `MeasurableEquiv` preserving product Haar measure.
3. **Driver's Axial-Gauge Spanning-Tree Pushforward (`measurePreserving_lassoMap`,
   `integral_gaugeInvariant_eq_faceHolonomy`):**
   the root-anchored face-lasso map `Γ.lassoMap : (Fin E → G) → (Fin F → G)` pushes the edge
   product Haar measure forward to the independent face product Haar measure, reducing the
   edge-variable integral of every continuous gauge-invariant observable to an independent-face
   integral.
4. **Instantiations for `U(N)`, `SU(N)`, and `SU(2)`:**
   proves inversion-invariance of `uNHaarMeasure N` (`measurePreserving_inv_uN`) and instantiates
   Driver's pushforward for `CompactU N` (`N ≥ 1`), `CompactSU N`, and `CompactSU 2`.
-/

namespace SymmetryPhysics.YangMills2D.PlanarGraphReduction

open MeasureTheory
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SU2D4

noncomputable section

/-! ### 1. Continuity of Holonomy, Gauge, and Triangular Change-of-Variables Maps -/

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma continuous_edgeStepHol {E : ℕ} (s : Fin E × Bool) :
    Continuous (fun U : Fin E → G => edgeStepHol U s) := by
  rcases s with ⟨e, b⟩; cases b
  · exact (continuous_apply e).inv
  · exact continuous_apply e

lemma continuous_edgePathHol {E : ℕ} (w : List (Fin E × Bool)) :
    Continuous (fun U : Fin E → G => edgePathHol U w) := by
  induction w with
  | nil => exact continuous_const
  | cons s w ih => exact (continuous_edgeStepHol s).mul ih

lemma continuous_wordEval {r : ℕ} (w : FaceWord r) :
    Continuous (fun H : Fin r → G => wordEval H w) := by
  induction w with
  | nil => exact continuous_const
  | cons s w ih =>
    have hs : Continuous (fun H : Fin r → G => stepEval H s) := by
      rcases s with ⟨c, b⟩; cases b
      · exact (continuous_apply c).inv
      · exact continuous_apply c
    exact hs.mul ih

lemma continuous_gaugeAct {V E : ℕ} (src tgt : Fin E → Fin V) (h : Fin V → G) :
    Continuous (fun U : Fin E → G => gaugeAct src tgt h U) :=
  continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

lemma continuous_treeGauge {V E F : ℕ} (Γ : PlanarGraph V E F) (v : Fin V) :
    Continuous (fun U : Fin E → G => Γ.treeGauge U v) :=
  continuous_edgePathHol (Γ.treePath v)

omit [IsTopologicalGroup G] in
lemma continuous_axialConfig {V E F : ℕ} (Γ : PlanarGraph V E F) :
    Continuous (fun Vc : Fin F → G => Γ.axialConfig Vc) :=
  continuous_pi fun e => by
    unfold PlanarGraph.axialConfig
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

lemma continuous_nonTreeFromFace {V E F : ℕ} (Γ : PlanarGraph V E F) :
    Continuous (fun H : Fin F → G => Γ.nonTreeFromFace H) :=
  continuous_pi fun f => continuous_wordEval (Γ.nonTreeToFaceWord f)

lemma continuous_faceHolonomyFromNonTree {V E F : ℕ} (Γ : PlanarGraph V E F) :
    Continuous (fun Vc : Fin F → G => Γ.faceHolonomyFromNonTree Vc) :=
  continuous_pi fun f => (continuous_edgePathHol (Γ.faceBoundary f)).comp (continuous_axialConfig Γ)

lemma continuous_axialFromFace {V E F : ℕ} (Γ : PlanarGraph V E F) :
    Continuous (fun H : Fin F → G => Γ.axialFromFace H) :=
  (continuous_axialConfig Γ).comp (continuous_nonTreeFromFace Γ)

lemma continuous_lassoMap {V E F : ℕ} (Γ : PlanarGraph V E F) :
    Continuous (fun U : Fin E → G => Γ.lassoMap U) :=
  continuous_pi fun f =>
    ((continuous_treeGauge Γ (Γ.faceBase f)).mul (continuous_edgePathHol (Γ.faceBoundary f))).mul
      (continuous_treeGauge Γ (Γ.faceBase f)).inv

end Continuity

/-! ### 2. Lower-Triangular Product-Haar Preservation -/

section HaarPushforward

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma measurePreserving_prod_lr_inv {α : Type*} [MeasurableSpace α]
    (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hinv : MeasurePreserving (Inv.inv : G → G) μ μ)
    (ν : Measure α) [SFinite ν] (sgn : Bool)
    {L R : α → G} (hL : Measurable L) (hR : Measurable R) :
    MeasurePreserving (fun p : G × α => (L p.2 * (if sgn then p.1 else p.1⁻¹) * R p.2, p.2))
      (μ.prod ν) (μ.prod ν) := by
  have hm : Measurable (fun p : G × α => (L p.2 * (if sgn then p.1 else p.1⁻¹) * R p.2, p.2)) := by
    refine (((hL.comp measurable_snd).mul ?_).mul (hR.comp measurable_snd)).prodMk measurable_snd
    cases sgn
    · exact continuous_inv.measurable.comp measurable_fst
    · exact measurable_fst
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun a => ?_
  have hcoord : MeasurePreserving (fun x : G => L a * (if sgn then x else x⁻¹) * R a) μ μ := by
    cases sgn
    · exact (measurePreserving_mul_right μ (R a)).comp ((measurePreserving_mul_left μ (L a)).comp hinv)
    · exact (measurePreserving_mul_right μ (R a)).comp (measurePreserving_mul_left μ (L a))
  exact hcoord.measure_preimage ((measurable_id.prodMk measurable_const) hs).nullMeasurableSet

/-- **Lower-Triangular Product-Haar Preservation:**
any map `Φ : (Fin n → G) → (Fin n → G)` of the lower-triangular form
`Φ H i = L i (H_{<i}) * (if sgn i then H i else (H i)⁻¹) * R i (H_{<i})`
with continuous coefficients `L, R` preserves the product Haar measure on `Fin n → G`. -/
theorem measurePreserving_lowerTriangular
    (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hinv : MeasurePreserving (Inv.inv : G → G) μ μ) :
    ∀ (n : ℕ) (Φ : (Fin n → G) → (Fin n → G))
      (sgn : Fin n → Bool)
      (L R : (i : Fin n) → (Fin i.1 → G) → G),
      (∀ i, Continuous (L i)) → (∀ i, Continuous (R i)) →
      (∀ H i, Φ H i = L i (fun j => H ⟨j.1, lt_trans j.2 i.2⟩) *
        (if sgn i then H i else (H i)⁻¹) *
        R i (fun j => H ⟨j.1, lt_trans j.2 i.2⟩)) →
      MeasurePreserving Φ (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ)
  | 0, Φ, _, _, _, _, _, _ => by
    have hΦ : Φ = id := funext fun H => funext fun i => i.elim0
    rw [hΦ]; exact MeasurePreserving.id _
  | n + 1, Φ, sgn, L, R, hL, hR, hΦ => by
    let Φ_init : (Fin n → G) → (Fin n → G) := fun y j =>
      L j.castSucc (fun k => y ⟨k.1, lt_trans k.2 j.2⟩) *
        (if sgn j.castSucc then y j else (y j)⁻¹) *
        R j.castSucc (fun k => y ⟨k.1, lt_trans k.2 j.2⟩)
    have hmp_init : MeasurePreserving Φ_init
        (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ) :=
      measurePreserving_lowerTriangular μ hinv n Φ_init (fun j => sgn j.castSucc)
        (fun j => L j.castSucc) (fun j => R j.castSucc)
        (fun j => hL j.castSucc) (fun j => hR j.castSucc) (fun _ _ => rfl)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) (Fin.last n)
    have hmp_e : MeasurePreserving e
        (Measure.pi fun _ : Fin (n + 1) => μ) (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)
    let T₁ : G × (Fin n → G) → G × (Fin n → G) :=
      fun p => (L (Fin.last n) p.2 * (if sgn (Fin.last n) then p.1 else p.1⁻¹) * R (Fin.last n) p.2, p.2)
    let T₂ : G × (Fin n → G) → G × (Fin n → G) :=
      fun p => (p.1, Φ_init p.2)
    have hmp_T₁ : MeasurePreserving T₁
        (μ.prod (Measure.pi fun _ : Fin n => μ)) (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      measurePreserving_prod_lr_inv μ hinv (Measure.pi fun _ : Fin n => μ) (sgn (Fin.last n))
        (hL (Fin.last n)).measurable (hR (Fin.last n)).measurable
    have hmp_T₂ : MeasurePreserving T₂
        (μ.prod (Measure.pi fun _ : Fin n => μ)) (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      (MeasurePreserving.id μ).prod hmp_init
    have hcomp : Φ = e.symm ∘ T₂ ∘ T₁ ∘ e := by
      funext H i
      simp only [Function.comp_apply, T₁, T₂, e, MeasurableEquiv.piFinSuccAbove_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      have hrem : ((Fin.insertNthEquiv (fun _ : Fin (n + 1) => G) (Fin.last n)).symm H).2 =
          fun j : Fin n => H j.castSucc := funext fun j => by
        change H ((Fin.last n).succAbove j) = H j.castSucc; rw [Fin.succAbove_last]
      have hval : ((Fin.insertNthEquiv (fun _ : Fin (n + 1) => G) (Fin.last n)).symm H).1 =
          H (Fin.last n) := rfl
      rw [hrem, hval]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.insertNth_apply_same, hΦ H (Fin.last n)]; rfl
      · have hcast : j.castSucc = (Fin.last n).succAbove j := by simp [Fin.succAbove_last]
        rw [hcast, Fin.insertNth_apply_succAbove, ← hcast, hΦ H j.castSucc]; rfl
    rw [hcomp]
    exact hmp_e.symm.comp (hmp_T₂.comp (hmp_T₁.comp hmp_e))

/-! ### 3. Triangular Non-Tree ↔ Face Bijection and Driver's Lasso Pushforward -/

/-- Evaluate a face word `w` whose letters all have index `< k` on a prefix tuple `h : Fin k → G`. -/
private def wordEvalPrefix {F k : ℕ} (w : FaceWord F) (hw : ∀ l ∈ w, l.1.1 < k)
    (h : Fin k → G) : G :=
  wordEval h (w.attach.map fun ⟨l, hl⟩ => (⟨l.1.1, hw l hl⟩, l.2))

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_wordEvalPrefix {F k : ℕ} (w : FaceWord F) (hw : ∀ l ∈ w, l.1.1 < k) :
    Continuous (wordEvalPrefix (G := G) w hw) :=
  continuous_wordEval _

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma wordEvalPrefix_eq {F k : ℕ} (hk : k ≤ F) (w : FaceWord F) (hw : ∀ l ∈ w, l.1.1 < k)
    (H : Fin F → G) :
    wordEvalPrefix w hw (fun j => H ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = wordEval H w := by
  unfold wordEvalPrefix
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, wordEval_cons]
    have hrest := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hmap : List.map ((fun x : { x // x ∈ l :: w } => ((⟨x.1.1.1, hw x.1 x.2⟩ : Fin k), x.1.2)) ∘
        fun x : { x // x ∈ w } => (⟨x.1, List.mem_cons_of_mem l x.2⟩ : { x // x ∈ l :: w })) w.attach =
        List.map (fun x : { x // x ∈ w } =>
          ((⟨x.1.1.1, hw x.1 (List.mem_cons_of_mem _ x.2)⟩ : Fin k), x.1.2)) w.attach := rfl
    rw [hmap, hrest]
    rcases l with ⟨c, b⟩; cases b <;> rfl

/-- Exact measurable equivalence between axial-gauge non-tree edge variables and independent face
holonomies on any `PlanarGraph V E F`. -/
def nonTreeFaceEquiv {V E F : ℕ} (Γ : PlanarGraph V E F) :
    (Fin F → G) ≃ᵐ (Fin F → G) where
  toFun := Γ.nonTreeFromFace
  invFun := Γ.faceHolonomyFromNonTree
  left_inv := Γ.faceHolonomyFromNonTree_nonTreeFromFace
  right_inv := Γ.nonTreeFromFace_faceHolonomyFromNonTree
  measurable_toFun := (continuous_nonTreeFromFace Γ).measurable
  measurable_invFun := (continuous_faceHolonomyFromNonTree Γ).measurable

/-- `nonTreeFromFace : (Fin F → G) → (Fin F → G)` preserves product Haar measure. -/
theorem measurePreserving_nonTreeFromFace {V E F : ℕ} (Γ : PlanarGraph V E F)
    (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hinv : MeasurePreserving (Inv.inv : G → G) μ μ) :
    MeasurePreserving (Γ.nonTreeFromFace (G := G))
      (Measure.pi fun _ : Fin F => μ) (Measure.pi fun _ : Fin F => μ) := by
  have hpre_lt (f : Fin F) : ∀ l ∈ Γ.expandNonTreeWord (Γ.facePrefix f), l.1.1 < f.1 :=
    fun l hl => Γ.expandNonTreeWord_lt (Γ.facePrefix_lt f) l hl
  have hsuf_lt (f : Fin F) : ∀ l ∈ Γ.expandNonTreeWord (Γ.faceSuffix f), l.1.1 < f.1 :=
    fun l hl => Γ.expandNonTreeWord_lt (Γ.faceSuffix_lt f) l hl
  let L : (f : Fin F) → (Fin f.1 → G) → G := fun f h =>
    if Γ.faceSign f then (wordEvalPrefix (Γ.expandNonTreeWord (Γ.facePrefix f)) (hpre_lt f) h)⁻¹
    else wordEvalPrefix (Γ.expandNonTreeWord (Γ.faceSuffix f)) (hsuf_lt f) h
  let R : (f : Fin F) → (Fin f.1 → G) → G := fun f h =>
    if Γ.faceSign f then (wordEvalPrefix (Γ.expandNonTreeWord (Γ.faceSuffix f)) (hsuf_lt f) h)⁻¹
    else wordEvalPrefix (Γ.expandNonTreeWord (Γ.facePrefix f)) (hpre_lt f) h
  refine measurePreserving_lowerTriangular μ hinv F (Γ.nonTreeFromFace (G := G)) Γ.faceSign L R
    (fun f => by dsimp only [L]; split_ifs; exact (continuous_wordEvalPrefix _ _).inv; exact continuous_wordEvalPrefix _ _)
    (fun f => by dsimp only [R]; split_ifs; exact (continuous_wordEvalPrefix _ _).inv; exact continuous_wordEvalPrefix _ _)
    (fun H f => ?_)
  dsimp only [L, R]
  unfold PlanarGraph.nonTreeFromFace
  rw [Γ.nonTreeToFaceWord_eq f]
  have hP := wordEvalPrefix_eq (le_of_lt f.2) (Γ.expandNonTreeWord (Γ.facePrefix f)) (hpre_lt f) H
  have hS := wordEvalPrefix_eq (le_of_lt f.2) (Γ.expandNonTreeWord (Γ.faceSuffix f)) (hsuf_lt f) H
  cases hsign : Γ.faceSign f
  · simp only [Bool.false_eq_true, ↓reduceIte, wordEval_append, wordEval_singleton,
      stepEval, hP, hS]
  · simp only [↓reduceIte, wordEval_append, wordEval_singleton, wordEval_wordInv,
      stepEval, hP, hS]

/-- `faceHolonomyFromNonTree : (Fin F → G) → (Fin F → G)` preserves product Haar measure. -/
theorem measurePreserving_faceHolonomyFromNonTree {V E F : ℕ} (Γ : PlanarGraph V E F)
    (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hinv : MeasurePreserving (Inv.inv : G → G) μ μ) :
    MeasurePreserving (Γ.faceHolonomyFromNonTree (G := G))
      (Measure.pi fun _ : Fin F => μ) (Measure.pi fun _ : Fin F => μ) :=
  (measurePreserving_nonTreeFromFace Γ μ hinv).symm (nonTreeFaceEquiv Γ)

/-- Equivalence splitting `Fin E` into spanning-tree edges and bounded faces (non-tree edges). -/
def edgeEquivTreeNonTree {V E F : ℕ} (Γ : PlanarGraph V E F) :
    Fin E ≃ { e : Fin E // Γ.isTreeEdge e = true } ⊕ Fin F where
  toFun e :=
    if h : Γ.isTreeEdge e = true then Sum.inl ⟨e, h⟩
    else Sum.inr (Γ.nonTreeEdge.symm ⟨e, by cases hb : Γ.isTreeEdge e <;> simp_all⟩)
  invFun := Sum.elim Subtype.val (fun f => (Γ.nonTreeEdge f).1)
  left_inv e := by
    by_cases h : Γ.isTreeEdge e = true
    · simp [h]
    · simp only [dif_neg h, Sum.elim_inr]; simp
  right_inv x := by
    rcases x with ⟨e, he⟩ | f
    · simp [he]
    · have hf : ¬(Γ.isTreeEdge (Γ.nonTreeEdge f).1 = true) := by simp [(Γ.nonTreeEdge f).2]
      dsimp only [Sum.elim_inr]
      simp [hf]

/-- **Driver's Axial-Gauge Spanning-Tree Pushforward Theorem (General Compact Group):**
for every graph `Γ : PlanarGraph V E F` equipped with its rooted spanning tree and triangular
face-edge bijection, the root-anchored face-lasso map `Γ.lassoMap : (Fin E → G) → (Fin F → G)`
pushes the edge product Haar measure forward to the independent face product Haar measure on
`Fin F → G`. -/
theorem measurePreserving_lassoMap {V E F : ℕ} (Γ : PlanarGraph V E F)
    (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hinv : MeasurePreserving (Inv.inv : G → G) μ μ) :
    MeasurePreserving (Γ.lassoMap (G := G))
      (Measure.pi fun _ : Fin E => μ) (Measure.pi fun _ : Fin F => μ) := by
  let T := { e : Fin E // Γ.isTreeEdge e = true }
  let μT : Measure (T → G) := Measure.pi fun _ : T => μ
  let μF : Measure (Fin F → G) := Measure.pi fun _ : Fin F => μ
  let e_sp : (Fin E → G) ≃ᵐ (T → G) × (Fin F → G) :=
    (MeasurableEquiv.piCongrLeft (fun _ => G) (edgeEquivTreeNonTree Γ)).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => G))
  have hmp_sp : MeasurePreserving e_sp (Measure.pi fun _ : Fin E => μ) (μT.prod μF) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : T ⊕ Fin F => μ)).comp
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : T ⊕ Fin F => μ) (edgeEquivTreeNonTree Γ))
  have hcomb_tree (uT : T → G) (uN : Fin F → G) (e : Fin E) (he : Γ.isTreeEdge e = true) :
      e_sp.symm (uT, uN) e = uT ⟨e, he⟩ := by
    change Sum.elim uT uN (edgeEquivTreeNonTree Γ e) = uT ⟨e, he⟩
    simp [edgeEquivTreeNonTree, he]
  have hcomb_nonTree (uT : T → G) (uN : Fin F → G) (f : Fin F) :
      e_sp.symm (uT, uN) (Γ.nonTreeEdge f).1 = uN f := by
    change Sum.elim uT uN (edgeEquivTreeNonTree Γ (Γ.nonTreeEdge f).1) = uN f
    have hf : ¬(Γ.isTreeEdge (Γ.nonTreeEdge f).1 = true) := by simp [(Γ.nonTreeEdge f).2]
    simp only [edgeEquivTreeNonTree, Equiv.coe_fn_mk, dif_neg hf, Sum.elim_inr]
    congr 1; exact Γ.nonTreeEdge.symm_apply_apply f
  let gT (uT : T → G) : Fin V → G := Γ.treeGauge (e_sp.symm (uT, fun _ => 1))
  have hgT_eq (uT : T → G) (uN : Fin F → G) : Γ.treeGauge (e_sp.symm (uT, uN)) = gT uT :=
    funext fun v => Γ.treeGauge_congr_tree
      (fun e he => by rw [hcomb_tree uT uN e he, hcomb_tree uT (fun _ => 1) e he]) v
  have hlasso_eq (uT : T → G) (uN : Fin F → G) :
      Γ.lassoMap (e_sp.symm (uT, uN)) =
        Γ.faceHolonomyFromNonTree (fun f =>
          gT uT (Γ.src (Γ.nonTreeEdge f).1) * uN f * (gT uT (Γ.tgt (Γ.nonTreeEdge f).1))⁻¹) := by
    rw [Γ.lassoMap_eq_faceHolonomyFromNonTree]
    congr 1; funext f
    simp only [gaugeAct, hgT_eq, hcomb_nonTree]
  have hmp_lasso_cont : Measurable (Γ.lassoMap (G := G)) := (continuous_lassoMap Γ).measurable
  refine ⟨hmp_lasso_cont, Measure.ext fun s hs => ?_⟩
  rw [← hmp_sp.symm.map_eq, Measure.map_map hmp_lasso_cont e_sp.symm.measurable,
    Measure.map_apply (hmp_lasso_cont.comp e_sp.symm.measurable) hs,
    Measure.prod_apply ((hmp_lasso_cont.comp e_sp.symm.measurable) hs)]
  have hinner (uT : T → G) :
      μF (Prod.mk uT ⁻¹' (Γ.lassoMap ∘ e_sp.symm ⁻¹' s)) = μF s := by
    let trans : (Fin F → G) → (Fin F → G) := fun uN f =>
      gT uT (Γ.src (Γ.nonTreeEdge f).1) * uN f * (gT uT (Γ.tgt (Γ.nonTreeEdge f).1))⁻¹
    have hmp_trans : MeasurePreserving trans μF μF :=
      measurePreserving_pi _ _ fun f =>
        (measurePreserving_mul_right μ _).comp (measurePreserving_mul_left μ _)
    have hmp_row : MeasurePreserving (Γ.faceHolonomyFromNonTree ∘ trans) μF μF :=
      (measurePreserving_faceHolonomyFromNonTree Γ μ hinv).comp hmp_trans
    have hset : Prod.mk uT ⁻¹' (Γ.lassoMap ∘ e_sp.symm ⁻¹' s) =
        (Γ.faceHolonomyFromNonTree ∘ trans) ⁻¹' s := by
      ext uN; simp [hlasso_eq, trans]
    rw [hset]; exact hmp_row.measure_preimage hs.nullMeasurableSet
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]; rfl

/-- **General Gauge-Invariant Edge-to-Face Integral Reduction:**
for any continuous gauge-invariant observable `Φ : (Fin E → G) → E'` into a Banach space `E'`,
the edge-variable product Haar integral reduces identically to the independent face-holonomy
product Haar integral evaluated along `Γ.axialFromFace`. -/
theorem integral_gaugeInvariant_eq_faceHolonomy {V E F : ℕ} (Γ : PlanarGraph V E F)
    (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hinv : MeasurePreserving (Inv.inv : G → G) μ μ)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {Φ : (Fin E → G) → E'} (hΦ_cont : Continuous Φ)
    (hΦ_gauge : ∀ (h : Fin V → G) (U : Fin E → G), Φ (gaugeAct Γ.src Γ.tgt h U) = Φ U) :
    ∫ U : Fin E → G, Φ U ∂(Measure.pi fun _ : Fin E => μ) =
      ∫ H : Fin F → G, Φ (Γ.axialFromFace H) ∂(Measure.pi fun _ : Fin F => μ) := by
  have hrew : (fun U : Fin E → G => Φ U) = fun U => Φ (Γ.axialFromFace (Γ.lassoMap U)) :=
    funext fun U => by rw [← Γ.gaugeAct_treeGauge_eq_axialFromFace_lassoMap, hΦ_gauge]
  rw [hrew, ← (measurePreserving_lassoMap Γ μ hinv).map_eq]
  exact (integral_map (continuous_lassoMap Γ).measurable.aemeasurable
    (hΦ_cont.comp (continuous_axialFromFace Γ)).aestronglyMeasurable).symm

end HaarPushforward

/-! ### 4. Instantiations for `CompactU N`, `CompactSU N`, and `CompactSU 2` -/

private lemma measurePreserving_inv_circle :
    MeasurePreserving (Inv.inv : Circle → Circle) circleHaarMeasure circleHaarMeasure := by
  refine ⟨continuous_inv.measurable, ?_⟩
  have hcomp : (Inv.inv : Circle → Circle) ∘ Circle.exp =
      Circle.exp ∘ (fun φ : ℝ => 2 * Real.pi - φ) :=
    funext fun φ => by simp [Circle.exp_sub, Circle.exp_two_pi]
  have hvol_sub : MeasurePreserving (fun φ : ℝ => 2 * Real.pi - φ) volume volume := by
    have hfun : (fun φ : ℝ => 2 * Real.pi - φ) = (fun x : ℝ => 2 * Real.pi + x) ∘ Neg.neg :=
      funext fun φ => by simp [sub_eq_add_neg]
    rw [hfun]
    exact (measurePreserving_add_left volume (2 * Real.pi)).comp (Measure.measurePreserving_neg volume)
  have hIoc_eq : volume.restrict (Set.Ioc 0 (2 * Real.pi)) =
      volume.restrict (Set.Ioo 0 (2 * Real.pi)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hpre_Ioo : (fun φ : ℝ => 2 * Real.pi - φ) ⁻¹' Set.Ioo 0 (2 * Real.pi) =
      Set.Ioo 0 (2 * Real.pi) := by
    ext φ; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hm_sub : Measurable (fun φ : ℝ => 2 * Real.pi - φ) := measurable_const.sub measurable_id
  have hmap_res : Measure.map (fun φ : ℝ => 2 * Real.pi - φ) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) =
      volume.restrict (Set.Ioc 0 (2 * Real.pi)) := by
    rw [hIoc_eq]; refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hm_sub hs, Measure.restrict_apply (hm_sub hs), Measure.restrict_apply hs]
    conv_lhs => rw [← hpre_Ioo, ← Set.preimage_inter]
    exact hvol_sub.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet
  rw [circleHaarMeasure, Measure.map_smul,
    Measure.map_map continuous_inv.measurable Circle.exp.continuous.measurable, hcomp,
    ← Measure.map_map Circle.exp.continuous.measurable hm_sub, hmap_res]

/-- Inversion invariance of the normalized bi-invariant Haar measure `uNHaarMeasure N` (`N ≥ 1`). -/
theorem measurePreserving_inv_uN (N : ℕ) [NeZero N] :
    MeasurePreserving (Inv.inv : CompactU N → CompactU N) (uNHaarMeasure N) (uNHaarMeasure N) := by
  have hprod : MeasurePreserving (fun p : Circle × CompactSU N => (p.1⁻¹, p.2⁻¹))
      (circleHaarMeasure.prod (suNHaarMeasure N)) (circleHaarMeasure.prod (suNHaarMeasure N)) :=
    measurePreserving_inv_circle.prod (measurePreserving_inv_suN N)
  refine ⟨continuous_inv.measurable, ?_⟩
  rw [uNHaarMeasure, Measure.map_map continuous_inv.measurable (continuous_u1MulSUN N).measurable]
  have hcomm : Inv.inv ∘ (u1MulSUN N : Circle × CompactSU N → CompactU N) =
      (u1MulSUN N) ∘ (fun p : Circle × CompactSU N => (p.1⁻¹, p.2⁻¹)) := funext fun p =>
    (map_inv (u1MulSUN N) p).symm
  rw [hcomm, ← Measure.map_map (continuous_u1MulSUN N).measurable hprod.measurable, hprod.map_eq]

/-- Driver's Haar pushforward instantiated for `CompactU N` (`1 ≤ N`). -/
theorem measurePreserving_lassoMap_uN {N V E F : ℕ} (hN : 1 ≤ N) (Γ : PlanarGraph V E F) :
    MeasurePreserving (Γ.lassoMap (G := CompactU N))
      (Measure.pi fun _ : Fin E => uNHaarMeasure N)
      (Measure.pi fun _ : Fin F => uNHaarMeasure N) := by
  have : NeZero N := ⟨by omega⟩
  exact measurePreserving_lassoMap Γ (uNHaarMeasure N) (measurePreserving_inv_uN N)

/-- Driver's Haar pushforward instantiated for `CompactSU N`. -/
theorem measurePreserving_lassoMap_suN {N V E F : ℕ} (Γ : PlanarGraph V E F) :
    MeasurePreserving (Γ.lassoMap (G := CompactSU N))
      (Measure.pi fun _ : Fin E => suNHaarMeasure N)
      (Measure.pi fun _ : Fin F => suNHaarMeasure N) :=
  measurePreserving_lassoMap Γ (suNHaarMeasure N) (measurePreserving_inv_suN N)

/-- Driver's Haar pushforward instantiated for `CompactSU 2` with `su2HaarMeasure`. -/
theorem measurePreserving_lassoMap_su2 {V E F : ℕ} (Γ : PlanarGraph V E F) :
    MeasurePreserving (Γ.lassoMap (G := CompactSU 2))
      (Measure.pi fun _ : Fin E => su2HaarMeasure)
      (Measure.pi fun _ : Fin F => su2HaarMeasure) :=
  measurePreserving_lassoMap Γ su2HaarMeasure measurePreserving_inv_su2

end

end SymmetryPhysics.YangMills2D.PlanarGraphReduction
