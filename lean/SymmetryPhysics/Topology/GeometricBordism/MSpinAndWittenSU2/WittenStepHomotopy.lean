/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.WittenSU2LevelMap
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.WittenStepSpinor

/-!
# Basepoint and Fiber Interpolation Lemmas for `WittenSU2` Stabilization

Provides the classifying-space homotopy `stepMidBase`, the norm-preserving nonnegative vector
blending `stepMidBlend`, tautological subspace membership `stepMid_vec_mem_taut`, and boundary
norm identities `stepMid_norm_u0_u1_le` used to build the pointed homotopy comparing the
Whitney-smash map and spectrum stabilization on `(ℍℙ^n)_+ ∧ MSpin`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped BigOperators Classical Quaternion RealInnerProductSpace unitInterval Topology
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.Theta
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
  SymmetryPhysics.Topology.GeometricBordism.QuatProj SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

/-! ### 1. Compact-Factor Quotient Helpers and `stepMidBase` -/

lemma isQuotientMap_prodMap_compact_left {K A B : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [TopologicalSpace A] [TopologicalSpace B] {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map (id : K → K) q) :=
  ⟨⟨TopologicalSpace.ext_iff.mpr fun U => by
      simp only [isOpen_coinduced]
      refine ⟨fun hU => hU.preimage (continuous_id.prodMap hq.continuous), fun hpre =>
        isOpen_iff_mem_nhds.mpr fun ⟨x, b⟩ hxb => ?_⟩
      obtain ⟨a₀, rfl⟩ := hq.surjective b
      have hUx : IsOpen (Set.ofPred fun x' : K => (x', q a₀) ∈ U) := hpre.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨C, hC_nhds, hC_closed, hC_sub⟩ := exists_mem_nhds_isClosed_subset (hUx.mem_nhds hxb)
      let V : Set B := Set.ofPred fun b' => ∀ x' ∈ C, (x', b') ∈ U
      have hV_open : IsOpen V := hq.isOpen_preimage.mp <| isOpen_iff_mem_nhds.mpr fun a ha => by
        obtain ⟨U₁, W, _, hW_open, hCsub, haW, hCW⟩ :=
          generalized_tube_lemma hC_closed.isCompact (isCompact_singleton (x := a)) hpre
            (by rintro ⟨x', a'⟩ ⟨hx', h1⟩; obtain rfl : a' = a := h1; exact ha x' hx')
        exact Filter.mem_of_superset (hW_open.mem_nhds (haW rfl)) fun a' ha' x' hx' =>
          hCW (Set.mk_mem_prod (hCsub hx') ha')
      exact Filter.mem_of_superset (prod_mem_nhds hC_nhds (hV_open.mem_nhds fun x' hx' => hC_sub hx'))
        fun ⟨x', b'⟩ ⟨hx', hb'⟩ => hb' x' hx'⟩,
    Function.surjective_id.prodMap hq.surjective⟩

lemma isQuotientMap_prodMap_compact_right {A B K : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map q (id : K → K)) :=
  (Homeomorph.prodComm K B).isQuotientMap.comp
    ((isQuotientMap_prodMap_compact_left (K := K) hq).comp (Homeomorph.prodComm A K).isQuotientMap)

private lemma extendByZero_comp {a b c : ℕ} (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c) (v : Fin a → ℝ) :
    extendByZero (f.trans g) v = extendByZero g (extendByZero f v) := by
  funext r
  by_cases h1 : ∃ i : Fin a, (f.trans g) i = r
  · rcases h1 with ⟨i, rfl⟩
    have h2 : ∃ j : Fin b, g j = g (f i) := ⟨f i, rfl⟩
    have h3 : ∃ i' : Fin a, f i' = f i := ⟨i, rfl⟩
    change (if h : ∃ i', g (f i') = g (f i) then v h.choose else 0) =
      if h : ∃ j, g j = g (f i) then (if h' : ∃ i', f i' = h.choose then v h'.choose else 0) else 0
    rw [dif_pos ⟨i, rfl⟩, dif_pos h2]
    have hj : h2.choose = f i := g.injective h2.choose_spec
    rw [dif_pos ⟨i, hj.symm⟩]; congr 1
    · exact f.injective ((g.injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ i', g (f i') = g (f i)))).trans
        (hj.symm.trans (Exists.choose_spec (⟨i, hj.symm⟩ : ∃ i', f i' = h2.choose)).symm))
  · change (if h : ∃ i', (f.trans g) i' = r then v h.choose else 0) =
      if h : ∃ j, g j = r then (if h' : ∃ i', f i' = h.choose then v h'.choose else 0) else 0
    rw [dif_neg h1]
    by_cases h2 : ∃ j : Fin b, g j = r
    · rw [dif_pos h2, dif_neg]; rintro ⟨i, hi⟩; exact h1 ⟨i, by change g (f i) = r; rw [hi]; exact h2.choose_spec⟩
    · rw [dif_neg h2]

private lemma spinEmbed_natAdd_comp {k : ℕ} (g : SpinGroup 4) :
    spinEmbed (Fin.natAddEmb (k + 1)) g =
      spinEmbed (Fin.natAddEmb k) (spinEmbed (Fin.natAddEmb 1) g) := by
  apply Subtype.ext; apply Subtype.ext
  have hemb : (Fin.natAddEmb (k + 1) : Fin 4 ↪ Fin (k + 5)) = (Fin.natAddEmb 1).trans (Fin.natAddEmb k) := by
    ext b; change (k + 1) + b.1 = k + (1 + b.1); omega
  have h1 : ∀ x : RealClifford false 4,
      cliffordEmbed ((Fin.natAddEmb 1).trans (Fin.natAddEmb k)) x =
        cliffordEmbed (Fin.natAddEmb k) (cliffordEmbed (Fin.natAddEmb 1) x) := fun x => by
    induction x using CliffordAlgebra.induction with
    | algebraMap r => simp
    | add a b iha ihb => simp [iha, ihb]
    | mul a b iha ihb => simp [iha, ihb]
    | ι v => rw [cliffordEmbed_ι, cliffordEmbed_ι, cliffordEmbed_ι, extendByZero_comp]
  rw [hemb]; exact h1 g.1.1

private lemma spinEmbed_castAdd5_eq {k : ℕ} (g : SpinGroup k) :
    spinEmbed (Fin.castAddEmb 5) g =
      spinEmbed (Fin.castAddEmb 4) (spinEmbed Fin.castSuccEmb g) := by
  apply Subtype.ext; apply Subtype.ext
  have hemb : (Fin.castAddEmb 5 : Fin k ↪ Fin (k + 5)) = Fin.castSuccEmb.trans (Fin.castAddEmb 4) := by
    ext b; rfl
  have h1 : ∀ x : RealClifford false k,
      cliffordEmbed (Fin.castSuccEmb.trans (Fin.castAddEmb 4)) x =
        cliffordEmbed (Fin.castAddEmb 4) (cliffordEmbed Fin.castSuccEmb x) := fun x => by
    induction x using CliffordAlgebra.induction with
    | algebraMap r => simp
    | add a b iha ihb => simp [iha, ihb]
    | mul a b iha ihb => simp [iha, ihb]
    | ι v => rw [cliffordEmbed_ι, cliffordEmbed_ι, cliffordEmbed_ι, extendByZero_comp]
  rw [hemb]; exact h1 g.1.1

private lemma continuous_spinorTensor5 {k m m' : ℕ} (hmm' : m ≤ m') :
    Continuous (fun p : I × RealSpinorSphere k (m + 1) =>
      spinorTensor5 hmm' (wittenStepSpinorPath p.1) (norm_wittenStepSpinorPath p.1) p.2) := by
  refine Continuous.subtype_mk ?_ _
  rw [(EuclideanSpace.equiv (Fin (m' + 1) × Finset (Fin (k + 5))) ℝ).toHomeomorph.isInducing.continuous_iff]
  refine continuous_pi fun ⟨j, S⟩ => ?_
  by_cases hj : j.1 < m + 1
  · refine (((EuclideanSpace.proj (⟨j.1, hj⟩, S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).mul
      ((EuclideanSpace.proj (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)).continuous.comp
        (continuous_wittenStepSpinorPath.comp continuous_fst))).congr fun p => ?_
    change _ = if hj' : j.1 < m + 1 then _ else 0; rw [dif_pos hj]; rfl
  · exact (continuous_const (y := (0 : ℝ))).congr fun p => by
      change (0 : ℝ) = if hj' : j.1 < m + 1 then _ else 0; rw [dif_neg hj]

/-- Basepoint homotopy `I × ℍℙ^{k0} × BSpin(k, N, m) → BSpin(k + 5, N + 2 + 4(k0 + 1), m')`. -/
def stepMidBase (k N m m' k0 : ℕ) (hmm' : m ≤ m') :
    C(I × QuatProjManifold k0 × (spinStructure k N m).B,
      (spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m').B) := by
  let θk := spinStructure k N m; let θR := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m'
  let P := PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N
  have : CompactSpace P := principalTotalHomeoProd.symm.compactSpace
  have : T2Space P := principalTotalHomeoProd.isEmbedding.t2Space
  let raw : I × QuatSphere k0 × P → θR.B :=
    fun ⟨τ, z, p⟩ => Quotient.mk _ (PrincipalTotal.mk
      (blockStiefel (stabilizeStiefel (by omega : N + 1 ≤ N + 2) p.frame) (quatFrame k0 z))
      (spinorTensor5 hmm' (wittenStepSpinorPath τ) (norm_wittenStepSpinorPath τ) p.fiber))
  let qb : Fin 4 → ℍ := fun a => match a with | 0 => 1 | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | 3 => ⟨0, 0, 0, 1⟩
  have hframe : Continuous (fun zp : I × QuatSphere k0 × P =>
      blockStiefel (stabilizeStiefel (by omega : N + 1 ≤ N + 2) zp.2.2.frame) (quatFrame k0 zp.2.1)) :=
    Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun a => by
      refine Fin.addCases (fun i₁ => Fin.addCases (fun a₁ => ?_) (fun _ => ?_) a)
        (fun i₂ => Fin.addCases (fun _ => ?_) (fun a₂ => ?_) a) i
      · exact ((continuous_apply a₁).comp ((continuous_apply i₁).comp
          ((continuous_subtype_val : Continuous fun F : Stiefel (k + 1) (N + 2) => F.1).comp
            ((stabilizeStiefel (by omega : N + 1 ≤ N + 2)).continuous.comp
              (continuous_fst.comp (principalTotalHomeoProd.continuous.comp (continuous_snd.comp continuous_snd))))))).congr
          fun _ => by simp; rfl
      · exact (continuous_const (y := (0 : ℝ))).congr fun _ => by simp
      · exact (continuous_const (y := (0 : ℝ))).congr fun _ => by simp
      · exact ((EuclideanSpace.proj i₂).continuous.comp ((quatToRealEquiv (k0 + 1)).continuous.comp
          (continuous_quatRightMul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
            (continuous_const (y := qb a₂))))).congr fun _ => by fin_cases a₂ <;> (simp [quatFrame, qb]; rfl)) _
  have hraw : Continuous raw := continuous_quotient_mk'.comp <|
    principalTotalHomeoProd.isInducing.continuous_iff.mpr <| hframe.prodMk
      ((continuous_spinorTensor5 hmm').comp (continuous_fst.prodMk
        (continuous_snd.comp (principalTotalHomeoProd.continuous.comp (continuous_snd.comp continuous_snd)))))
  have hresp : ∀ τ z₁ z₂ (p₁ p₂ : P), hpSetoid k0 z₁ z₂ → (MulAction.orbitRel (SpinGroup k) P).r p₁ p₂ →
      raw (τ, z₁, p₁) = raw (τ, z₂, p₂) := by
    rintro τ z₁ z₂ p₁ p₂ ⟨u, hu⟩ ⟨g, hg⟩
    have hz₂ : z₂ = sp1ActSphere k0 u z₁ := Subtype.ext hu.symm
    have hp₁ : p₁ = g • p₂ := hg.symm; subst hz₂; subst hp₁
    refine Quotient.sound ⟨spinEmbed (Fin.castAddEmb 5) g * spinEmbed (Fin.natAddEmb (k + 1)) (sp1ToSpin4 u), ?_⟩
    apply principalTotalEquivProd.injective; refine Prod.ext ?_ ?_
    · change soToOrthogonal (k + 5) (spinToSO (k + 5) _) •
        blockStiefel (stabilizeStiefel (by omega : N + 1 ≤ N + 2) p₂.frame) (quatFrame k0 (sp1ActSphere k0 u z₁)) =
        blockStiefel (stabilizeStiefel (by omega : N + 1 ≤ N + 2) (soToOrthogonal k (spinToSO k g) • p₂.frame)) (quatFrame k0 z₁)
      rw [spinEmbed_castAdd5_eq, ← blockStiefel_smul, ← stabilizeStiefel_smul, quatFrame_rightMul k0 z₁ u,
        ← mul_smul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_smul]
    · change (spinEmbed (Fin.castAddEmb 5) g * spinEmbed (Fin.natAddEmb (k + 1)) (sp1ToSpin4 u)) •
        spinorTensor5 hmm' (wittenStepSpinorPath τ) (norm_wittenStepSpinorPath τ) p₂.fiber =
        spinorTensor5 hmm' (wittenStepSpinorPath τ) (norm_wittenStepSpinorPath τ) (g • p₂.fiber)
      rw [mul_smul, spinEmbed_natAdd_comp, spinorTensor5_smul_right,
        show spinorTensor5 hmm' (cliffordRep false 5 (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 u)).1.1 (wittenStepSpinorPath τ)) _ p₂.fiber =
            spinorTensor5 hmm' (wittenStepSpinorPath τ) (norm_wittenStepSpinorPath τ) p₂.fiber from by
          apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
          change (if hj : j.1 < m + 1 then _ else 0) = if hj : j.1 < m + 1 then _ else 0
          by_cases hj : j.1 < m + 1
          · rw [dif_pos hj, dif_pos hj, cliffordRep_sp1_wittenStepSpinorPath]
          · rw [dif_neg hj, dif_neg hj],
        spinorTensor5_smul_left]
  let mid : I × QuatProjManifold k0 × P → θR.B :=
    fun ⟨τ, b₁, p⟩ => Quotient.liftOn b₁ (fun z => raw (τ, z, p)) fun z₁ z₂ h => hresp τ z₁ z₂ p p h ((MulAction.orbitRel (SpinGroup k) P).refl p)
  have hmid : Continuous mid :=
    (isQuotientMap_prodMap_compact_left (K := I) (isQuotientMap_prodMap_compact_right (K := P)
      (isQuotientMap_quotient_mk' (s := hpSetoid k0)))).continuous_iff.mpr hraw
  refine ⟨fun ⟨τ, b₁, b₂⟩ => Quotient.liftOn b₂ (fun p => mid (τ, b₁, p)) fun p₁ p₂ h =>
      Quotient.inductionOn b₁ fun z => hresp τ z z p₁ p₂ ((hpSetoid k0).refl z) h,
    (isQuotientMap_prodMap_compact_left (K := I) (isQuotientMap_prodMap_compact_left (K := QuatProjManifold k0)
      (isQuotientMap_quotient_mk' (s := MulAction.orbitRel (SpinGroup k) P)))).continuous_iff.mpr hmid⟩

lemma stepMidBase_zero (k N m m' k0 : ℕ) (hmm' : m ≤ m') (b₁ : QuatProjManifold k0)
    (b₂ : (spinStructure k N m).B) :
    stepMidBase k N m m' k0 hmm' (0, b₁, b₂) =
      SOEquivariantStructure.act (θ := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m') (rowShiftRot N k0)
        ((spinStabHom (k + 4) (N + 4 * (k0 + 1)) (N + 2 + 4 * (k0 + 1)) m m' (by omega) hmm').toFun
          (mspinWhitneyBase k N m k0 (b₁, b₂))) := by
  refine Quotient.inductionOn b₁ fun z => Quotient.inductionOn b₂ fun p => ?_
  refine Quotient.sound ⟨spinEmbed (Fin.natAddEmb k) colCycleSpin5Adj, ?_⟩
  apply principalTotalEquivProd.injective; refine Prod.ext ?_ ?_
  · exact rowShiftRot_blockStiefel k N k0 p.frame z colCycleSpin5Adj spinToSO_colCycleSpin5Adj
  · change spinEmbed (Fin.natAddEmb k) colCycleSpin5Adj • spinorStepEmbed hmm' (spinorTensorPlus k m p.fiber) =
      spinorTensor5 hmm' (wittenStepSpinorPath 0) (norm_wittenStepSpinorPath 0) p.fiber
    rw [← spinorTensor5_wittenSpinor5L hmm' p.fiber, spinorTensor5_smul_right]
    apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
    change (if hj : j.1 < m + 1 then _ else 0) = if hj : j.1 < m + 1 then _ else 0
    by_cases hj : j.1 < m + 1
    · rw [dif_pos hj, dif_pos hj, wittenStepSpinorPath_zero]
    · rw [dif_neg hj, dif_neg hj]

lemma stepMidBase_one (k N m m' k0 : ℕ) (hmm' : m ≤ m') (b₁ : QuatProjManifold k0)
    (b₂ : (spinStructure k N m).B) :
    stepMidBase k N m m' k0 hmm' (1, b₁, b₂) =
      mspinWhitneyBase (k + 1) (N + 2) m' k0
        (b₁, (spinStabHom k N (N + 2) m m' (by omega) hmm').toFun b₂) := by
  refine Quotient.inductionOn b₁ fun z => Quotient.inductionOn b₂ fun p => ?_
  change Quotient.mk _ (PrincipalTotal.mk _ (spinorTensor5 hmm' (wittenStepSpinorPath 1) _ p.fiber)) =
    Quotient.mk _ (PrincipalTotal.mk _ (spinorTensorPlus (k + 1) m' (spinorStepEmbed hmm' p.fiber)))
  congr 1; apply principalTotalEquivProd.injective; refine Prod.ext rfl ?_
  rw [show spinorTensor5 hmm' (wittenStepSpinorPath 1) (norm_wittenStepSpinorPath 1) p.fiber =
      spinorTensor5 hmm' wittenSpinor5R norm_wittenSpinor5R p.fiber from by
    apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
    change (if hj : j.1 < m + 1 then _ else 0) = if hj : j.1 < m + 1 then _ else 0
    by_cases hj : j.1 < m + 1
    · rw [dif_pos hj, dif_pos hj, wittenStepSpinorPath_one]
    · rw [dif_neg hj, dif_neg hj]]
  exact spinorTensor5_wittenSpinor5R hmm' p.fiber

/-! ### 2. Fiber Vector Blending and Continuity -/

private lemma stepMid_u0_vec {N k0 : ℕ} (v₂ : EuclideanSpace ℝ (Fin N))
    (v₁ : EuclideanSpace ℝ (Fin (4 * (k0 + 1)))) (t : ℝ) :
    let w₂ := mspinWhitneyScale (v₂, v₁)
    let u₀ := soActVec (rowShiftRot N k0)
      (radialScale 1 ‖w₂‖ |t| • snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t)
    let c₀ := if Real.sqrt (‖v₂‖ ^ 2 + ‖v₁‖ ^ 2) = 0 then (0 : ℝ) else max ‖v₂‖ ‖v₁‖ / Real.sqrt (‖v₂‖ ^ 2 + ‖v₁‖ ^ 2)
    let s₀ := radialScale 1 ‖w₂‖ |t|
    ∀ r : Fin (N + 2 + 4 * (k0 + 1)), u₀ r =
      if hr : r.1 < N then (s₀ * c₀) * v₂ ⟨r.1, hr⟩
      else if r.1 = N then s₀ * t
      else if r.1 = N + 1 then 0
      else (s₀ * c₀) * v₁ ⟨r.1 - (N + 2), by omega⟩ := by
  intro w₂ u₀ c₀ s₀ r
  have hw₂ : w₂ = (EuclideanSpace.equiv _ ℝ).symm (Fin.addCases (fun i => (c₀ • v₂) i) (fun j => (c₀ • v₁) j)) := by
    apply PiLp.ext; intro i; dsimp only [w₂, mspinWhitneyScale, c₀]
    split_ifs with h0
    · refine Fin.addCases (fun i₁ => by simp) (fun i₂ => by simp) i
    · refine Fin.addCases (fun i₁ => by simp [Fin.addCases_left, smul_eq_mul])
        (fun i₂ => by simp [Fin.addCases_right, smul_eq_mul]) i
  have hlin : u₀ = s₀ • soActVec (rowShiftRot N k0)
      (snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t) := by
    apply PiLp.ext; intro i; change ((rowShiftRot N k0).1 *ᵥ (s₀ • _)) i = _; rw [Matrix.mulVec_smul]; rfl
  rw [hlin, hw₂, rowShiftRot_soActVec_snoc]
  change s₀ * Fin.addCases (motive := fun _ => ℝ) (fun i => snocPad (by omega : N + 1 ≤ N + 2) (c₀ • v₂) t i)
    (fun j => (c₀ • v₁) j) r = _
  refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
  · rw [Fin.addCases_left]
    change s₀ * (if h1 : r₁.1 < N + 1 then Fin.snoc (α := fun _ => ℝ) (fun a => (c₀ • v₂) a) t ⟨r₁.1, h1⟩ else 0) = _
    by_cases hN : r₁.1 < N
    · rw [dif_pos (by omega), dif_pos (by simpa using hN)]; simp [Fin.snoc, hN]; ring
    · by_cases hEq : r₁.1 = N
      · rw [dif_pos (by omega), dif_neg (by simpa using hN), if_pos (by simpa using hEq)]; simp [Fin.snoc, hN]
      · rw [dif_neg (by omega), dif_neg (by simpa using hN), if_neg (by simpa using hEq), if_pos (by simp; omega), mul_zero]
  · rw [Fin.addCases_right, dif_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
    change s₀ * (c₀ * v₁ r₂) = (s₀ * c₀) * v₁ ⟨N + 2 + r₂.1 - (N + 2), _⟩
    rw [← mul_assoc]; exact congrArg ((s₀ * c₀) * v₁ ·) (Fin.ext (by dsimp; omega))

private lemma stepMid_u1_vec {N k0 : ℕ} (v₂ : EuclideanSpace ℝ (Fin N))
    (v₁ : EuclideanSpace ℝ (Fin (4 * (k0 + 1)))) (t : ℝ) :
    let w₂' := radialScale 1 ‖v₂‖ |t| • snocPad (by omega : N + 1 ≤ N + 2) v₂ t
    let u₁ := mspinWhitneyScale (w₂', v₁)
    let s₁ := radialScale 1 ‖v₂‖ |t|
    let c₂ := if Real.sqrt (‖w₂'‖ ^ 2 + ‖v₁‖ ^ 2) = 0 then (0 : ℝ) else max ‖w₂'‖ ‖v₁‖ / Real.sqrt (‖w₂'‖ ^ 2 + ‖v₁‖ ^ 2)
    ∀ r : Fin (N + 2 + 4 * (k0 + 1)), u₁ r =
      if hr : r.1 < N then (c₂ * s₁) * v₂ ⟨r.1, hr⟩
      else if r.1 = N then (c₂ * s₁) * t
      else if r.1 = N + 1 then 0
      else c₂ * v₁ ⟨r.1 - (N + 2), by omega⟩ := by
  intro w₂' u₁ s₁ c₂ r
  have hu1_eq : u₁ r = c₂ * Fin.addCases (motive := fun _ => ℝ) (fun i => w₂' i) (fun j => v₁ j) r := by
    dsimp only [u₁, mspinWhitneyScale, c₂]; split_ifs <;> simp
  rw [hu1_eq]; refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
  · rw [Fin.addCases_left]
    change c₂ * (s₁ * (if h1 : r₁.1 < N + 1 then Fin.snoc (α := fun _ => ℝ) (fun a => v₂ a) t ⟨r₁.1, h1⟩ else 0)) = _
    by_cases hN : r₁.1 < N
    · rw [dif_pos (by omega), dif_pos (by simpa using hN)]; simp [Fin.snoc, hN]; ring
    · by_cases hEq : r₁.1 = N
      · rw [dif_pos (by omega), dif_neg (by simpa using hN), if_pos (by simpa using hEq)]; simp [Fin.snoc, hN]; ring
      · rw [dif_neg (by omega), dif_neg (by simpa using hN), if_neg (by simpa using hEq), if_pos (by simp; omega), mul_zero, mul_zero]
  · rw [Fin.addCases_right, dif_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
    exact congrArg (c₂ * v₁ ·) (Fin.ext (by dsimp; omega))

private lemma radialScale_one_nonneg (a b : ℝ) : 0 ≤ radialScale 1 a b := by
  dsimp only [radialScale]; split_ifs with h
  · exact le_refl 0
  · exact div_nonneg (le_min zero_le_one (by simp [Real.sqrt_nonneg])) (Real.sqrt_nonneg _)

lemma stepMid_inner_nonneg {N k0 : ℕ} (v₂ : EuclideanSpace ℝ (Fin N))
    (v₁ : EuclideanSpace ℝ (Fin (4 * (k0 + 1)))) (t : ℝ) :
    let w₂ := mspinWhitneyScale (v₂, v₁)
    let u₀ := soActVec (rowShiftRot N k0)
      (radialScale 1 ‖w₂‖ |t| • snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t)
    let w₂' := radialScale 1 ‖v₂‖ |t| • snocPad (by omega : N + 1 ≤ N + 2) v₂ t
    let u₁ := mspinWhitneyScale (w₂', v₁)
    0 ≤ inner ℝ u₀ u₁ := by
  intro w₂ u₀ w₂' u₁
  rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun r _ => ?_
  rw [RCLike.inner_apply, conj_trivial, stepMid_u0_vec, stepMid_u1_vec]
  have hs0 : 0 ≤ radialScale 1 ‖w₂‖ |t| := radialScale_one_nonneg _ _
  have hs1 : 0 ≤ radialScale 1 ‖v₂‖ |t| := radialScale_one_nonneg _ _
  have hc0 : 0 ≤ if Real.sqrt (‖v₂‖ ^ 2 + ‖v₁‖ ^ 2) = 0 then (0 : ℝ) else max ‖v₂‖ ‖v₁‖ / Real.sqrt (‖v₂‖ ^ 2 + ‖v₁‖ ^ 2) := by
    split_ifs; · exact le_refl 0
    · exact div_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hc2 : 0 ≤ if Real.sqrt (‖w₂'‖ ^ 2 + ‖v₁‖ ^ 2) = 0 then (0 : ℝ) else max ‖w₂'‖ ‖v₁‖ / Real.sqrt (‖w₂'‖ ^ 2 + ‖v₁‖ ^ 2) := by
    split_ifs; · exact le_refl 0
    · exact div_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) (Real.sqrt_nonneg _)
  by_cases h1 : r.1 < N
  · rw [dif_pos h1, dif_pos h1]; nlinarith [sq_nonneg (v₂ ⟨r.1, h1⟩), mul_nonneg (mul_nonneg hs0 hc0) (mul_nonneg hc2 hs1)]
  · rw [dif_neg h1, dif_neg h1]; by_cases h2 : r.1 = N
    · rw [if_pos h2, if_pos h2]; nlinarith [sq_nonneg t, mul_nonneg hs0 (mul_nonneg hc2 hs1)]
    · rw [if_neg h2, if_neg h2]; by_cases h3 : r.1 = N + 1
      · rw [if_pos h3, if_pos h3]; norm_num
      · rw [if_neg h3, if_neg h3]; nlinarith [sq_nonneg (v₁ ⟨r.1 - (N + 2), by omega⟩), mul_nonneg (mul_nonneg hs0 hc0) hc2]

def stepMidBlend {d : ℕ} (τ : I) (u₀ u₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let raw := (1 - τ.1) • u₀ + τ.1 • u₁
  let tnorm := (1 - τ.1) * ‖u₀‖ + τ.1 * ‖u₁‖
  if raw = 0 then 0 else (tnorm / ‖raw‖) • raw

lemma norm_stepMidBlend {d : ℕ} (τ : I) (u₀ u₁ : EuclideanSpace ℝ (Fin d)) (hinn : 0 ≤ inner ℝ u₀ u₁) :
    ‖stepMidBlend τ u₀ u₁‖ = (1 - τ.1) * ‖u₀‖ + τ.1 * ‖u₁‖ := by
  have h1τ : 0 ≤ 1 - τ.1 := sub_nonneg.mpr τ.2.2; have hτ : 0 ≤ τ.1 := τ.2.1
  have htn : 0 ≤ (1 - τ.1) * ‖u₀‖ + τ.1 * ‖u₁‖ := add_nonneg (mul_nonneg h1τ (norm_nonneg _)) (mul_nonneg hτ (norm_nonneg _))
  dsimp only [stepMidBlend]; split_ifs with h0
  · rw [norm_zero]
    have hsq : ‖(1 - τ.1) • u₀ + τ.1 • u₁‖ ^ 2 =
        (1 - τ.1) ^ 2 * ‖u₀‖ ^ 2 + 2 * (1 - τ.1) * τ.1 * inner ℝ u₀ u₁ + τ.1 ^ 2 * ‖u₁‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h1τ, abs_of_nonneg hτ, inner_smul_left, inner_smul_right]; simp; ring
    rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
    have h1 : (1 - τ.1) * ‖u₀‖ = 0 := by nlinarith [sq_nonneg ((1 - τ.1) * ‖u₀‖), sq_nonneg (τ.1 * ‖u₁‖), mul_nonneg (mul_nonneg h1τ hτ) hinn]
    have h2 : τ.1 * ‖u₁‖ = 0 := by nlinarith [sq_nonneg ((1 - τ.1) * ‖u₀‖), sq_nonneg (τ.1 * ‖u₁‖), mul_nonneg (mul_nonneg h1τ hτ) hinn]
    linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg htn (norm_nonneg _)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]

lemma stepMidBlend_zero {d : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin d)) : stepMidBlend 0 u₀ u₁ = u₀ := by
  unfold stepMidBlend; simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul]
  split_ifs with h0; · exact h0.symm
  · rw [div_self (norm_ne_zero_iff.mpr h0), one_smul]

lemma stepMidBlend_one {d : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin d)) : stepMidBlend 1 u₀ u₁ = u₁ := by
  unfold stepMidBlend; simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul]
  split_ifs with h0; · exact h0.symm
  · rw [div_self (norm_ne_zero_iff.mpr h0), one_smul]

lemma continuous_stepMidBlend {α : Type*} [TopologicalSpace α] {d : ℕ}
    (τ : α → I) (u₀ u₁ : α → EuclideanSpace ℝ (Fin d))
    (hτ : Continuous τ) (hu₀ : Continuous u₀) (hu₁ : Continuous u₁)
    (hinn : ∀ x, 0 ≤ inner ℝ (u₀ x) (u₁ x)) :
    Continuous (fun x => stepMidBlend (τ x) (u₀ x) (u₁ x)) := by
  rw [continuous_iff_continuousAt]; intro x
  let raw : α → EuclideanSpace ℝ (Fin d) := fun y => (1 - (τ y).1) • u₀ y + (τ y).1 • u₁ y
  let tnorm : α → ℝ := fun y => (1 - (τ y).1) * ‖u₀ y‖ + (τ y).1 * ‖u₁ y‖
  have hraw_c : Continuous raw := ((continuous_const.sub (continuous_subtype_val.comp hτ)).smul hu₀).add
    ((continuous_subtype_val.comp hτ).smul hu₁)
  have htn_c : Continuous tnorm := ((continuous_const.sub (continuous_subtype_val.comp hτ)).mul hu₀.norm).add
    ((continuous_subtype_val.comp hτ).mul hu₁.norm)
  by_cases h0 : raw x = 0
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hval0 : stepMidBlend (τ x) (u₀ x) (u₁ x) = 0 := by unfold stepMidBlend; exact if_pos h0
    have htn0 : tnorm x = 0 := by
      have := norm_stepMidBlend (τ x) (u₀ x) (u₁ x) (hinn x); rw [hval0, norm_zero] at this; exact this.symm
    have hev : ∀ᶠ y in 𝓝 x, |tnorm y| < ε := (Metric.tendsto_nhds.mp htn_c.continuousAt ε hε).mono fun y hy => by
      simpa [Real.dist_eq, htn0] using hy
    exact hev.mono fun y hy => by
      rw [hval0, dist_zero_right, norm_stepMidBlend _ _ _ (hinn y)]
      exact lt_of_le_of_lt (le_abs_self _) hy
  · have hopen : ∀ᶠ y in 𝓝 x, raw y ≠ 0 := hraw_c.continuousAt.eventually_ne h0
    have hcont_at : ContinuousAt (fun y => (tnorm y / ‖raw y‖) • raw y) x :=
      (htn_c.continuousAt.div hraw_c.norm.continuousAt (norm_ne_zero_iff.mpr h0)).smul hraw_c.continuousAt
    exact hcont_at.congr (hopen.mono fun y hy => by unfold stepMidBlend; exact (if_neg hy).symm)

lemma continuous_mspinWhitneyScale {N M : ℕ} :
    Continuous (mspinWhitneyScale (N := N) (M := M)) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  by_cases hv : Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) = 0
  · rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun w hw => ?_⟩
    have hv0 : v = (0, 0) := by
      have hsq : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 0 := by have := congrArg (· ^ 2) hv; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.1]))
        (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.2]))
    have h0 : mspinWhitneyScale v = 0 := by simp [mspinWhitneyScale, hv]
    rw [hv0, Prod.dist_eq] at hw; rw [h0, dist_zero_right, norm_mspinWhitneyScale]; simpa [dist_zero_right] using hw
  · have hcont_nz : ContinuousAt (fun w : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) =>
        (max ‖w.1‖ ‖w.2‖ / Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) •
          (WithLp.toLp 2 (Fin.addCases (fun i₁ => w.1 i₁) (fun i₂ => w.2 i₂)) : EuclideanSpace ℝ (Fin (N + M)))) v :=
      (((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)).continuousAt.div
        (Real.continuous_sqrt.comp (((continuous_norm.comp continuous_fst).pow 2).add ((continuous_norm.comp continuous_snd).pow 2))).continuousAt hv).smul
        ((EuclideanSpace.equiv _ ℝ).symm.continuous.comp (continuous_pi fun i =>
          Fin.addCases (fun i₁ => ((EuclideanSpace.proj i₁).continuous.comp continuous_fst).congr fun _ => by simp)
            (fun i₂ => ((EuclideanSpace.proj i₂).continuous.comp continuous_snd).congr fun _ => by simp) i)).continuousAt
    refine hcont_nz.congr ?_
    filter_upwards [(isOpen_ne.preimage (Real.continuous_sqrt.comp (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp continuous_snd).pow 2)))).mem_nhds hv] with w hw
    have hw' : Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ≠ 0 := hw
    change _ = if Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) = 0 then 0 else _; rw [if_neg hw']

/-! ### 3. Tautological Membership, Boundary Norm, and Compactness -/

lemma stepMid_vec_mem_taut (k N m m' k0 : ℕ) (hmm' : m ≤ m') (τ : I)
    (d₁ : DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0))
    (d₂ : DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) (s : I) :
    let θR := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m'
    let v₁ := quatToRealEquiv (k0 + 1) d₁.1.2.1; let v₂ := d₂.1.2.1; let t : ℝ := 2 * s.1 - 1
    let w₂ := mspinWhitneyScale (v₂, v₁)
    let u₀ := soActVec (rowShiftRot N k0)
      (radialScale 1 ‖w₂‖ |t| • snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t)
    let w₂' := radialScale 1 ‖v₂‖ |t| • snocPad (by omega : N + 1 ≤ N + 2) v₂ t
    let u₁ := mspinWhitneyScale (w₂', v₁)
    (θR.map (stepMidBase k N m m' k0 hmm' (τ, d₁.1.1, d₂.1.1))).1 *ᵥ
      (stepMidBlend τ u₀ u₁ : Fin _ → ℝ) = stepMidBlend τ u₀ u₁ := by
  intro θR v₁ v₂ t w₂ u₀ w₂' u₁
  have hP0 : θR.map (stepMidBase k N m m' k0 hmm' (τ, d₁.1.1, d₂.1.1)) =
      θR.map (stepMidBase k N m m' k0 hmm' (0, d₁.1.1, d₂.1.1)) := by
    refine Quotient.inductionOn d₁.1.1 fun z => Quotient.inductionOn d₂.1.1 fun p => rfl
  have hP1 : θR.map (stepMidBase k N m m' k0 hmm' (τ, d₁.1.1, d₂.1.1)) =
      θR.map (stepMidBase k N m m' k0 hmm' (1, d₁.1.1, d₂.1.1)) := by
    refine Quotient.inductionOn d₁.1.1 fun z => Quotient.inductionOn d₂.1.1 fun p => rfl
  have hu₀_mem : (θR.map (stepMidBase k N m m' k0 hmm' (τ, d₁.1.1, d₂.1.1))).1 *ᵥ (u₀ : Fin _ → ℝ) = u₀ := by
    rw [hP0, stepMidBase_zero]
    let fL := spinStabHom (k + 4) (N + 4 * (k0 + 1)) (N + 2 + 4 * (k0 + 1)) m m' (by omega) hmm'
    have hmap : θR.map (SOEquivariantStructure.act (θ := θR) (rowShiftRot N k0) (fL.toFun (mspinWhitneyBase k N m k0 (d₁.1.1, d₂.1.1)))) =
        rowShiftRot N k0 • padGr (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1))
          (stabilizeGr ((spinStructure (k + 4) (N + 4 * (k0 + 1)) m).map (mspinWhitneyBase k N m k0 (d₁.1.1, d₂.1.1)))) := by
      rw [SOEquivariantStructure.map_act]
      exact congrArg (rowShiftRot N k0 • ·) (fL.map_comp (mspinWhitneyBase k N m k0 (d₁.1.1, d₂.1.1)))
    rw [hmap]
    refine soActVec_mem_taut (θ := unorientedStructure (k + 5) (N + 2 + 4 * (k0 + 1))) (rowShiftRot N k0) _ _ ?_
    change _ *ᵥ (radialScale 1 ‖w₂‖ |t| • (snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t : Fin _ → ℝ)) = _
    rw [Matrix.mulVec_smul]
    exact congrArg (radialScale 1 ‖w₂‖ |t| • ·)
      (padStabGr_mulVec_snocPad (by omega) _ w₂ t (mspinWhitneyScale_mem d₁.1.1 d₂.1.1 d₂.1.2 d₁.1.2))
  have hu₁_mem : (θR.map (stepMidBase k N m m' k0 hmm' (τ, d₁.1.1, d₂.1.1))).1 *ᵥ (u₁ : Fin _ → ℝ) = u₁ := by
    rw [hP1, stepMidBase_one]
    let fK := spinStabHom k N (N + 2) m m' (by omega) hmm'
    have hw₂'_mem : ((spinStructure (k + 1) (N + 2) m').map (fK.toFun d₂.1.1)).1 *ᵥ (w₂' : Fin _ → ℝ) = w₂' := by
      have hfk : (spinStructure (k + 1) (N + 2) m').map (fK.toFun d₂.1.1) =
          padGr (by omega : N + 1 ≤ N + 2) (stabilizeGr ((spinStructure k N m).map d₂.1.1)) := fK.map_comp d₂.1.1
      rw [hfk]; change (padGr (by omega) (stabilizeGr _)).1 *ᵥ (radialScale 1 ‖v₂‖ |t| • (snocPad (by omega : N + 1 ≤ N + 2) v₂ t : Fin _ → ℝ)) = _
      rw [Matrix.mulVec_smul]
      exact congrArg (radialScale 1 ‖v₂‖ |t| • ·) (padStabGr_mulVec_snocPad (by omega) _ v₂ t d₂.1.2.2)
    exact mspinWhitneyScale_mem (k := k + 1) (N := N + 2) (m := m') d₁.1.1 (fK.toFun d₂.1.1) ⟨w₂', hw₂'_mem⟩ d₁.1.2
  dsimp only [stepMidBlend]; split_ifs with h0
  · exact Matrix.mulVec_zero _
  · change _ *ᵥ ((_ / _) • ((1 - τ.1) • (u₀ : Fin _ → ℝ) + τ.1 • (u₁ : Fin _ → ℝ))) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu₀_mem, hu₁_mem]; rfl

private lemma norm_radialScale_snocPad_one {N N' : ℕ} (hNN' : N + 1 ≤ N')
    (v : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ‖radialScale 1 ‖v‖ |r| • snocPad hNN' v r‖ = min 1 (Real.sqrt (‖v‖ ^ 2 + r ^ 2)) := by
  have hsn : ‖snocPad hNN' v r‖ = Real.sqrt (‖v‖ ^ 2 + r ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), snocPad_norm_sq]
  rw [norm_smul, hsn]; dsimp only [radialScale]; simp only [sq_abs, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
  split_ifs with h0
  · simp [h0]
  · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)),
      div_mul_cancel₀ _ h0]

lemma stepMid_norm_u0_u1_le {N k0 : ℕ} (v₂ : EuclideanSpace ℝ (Fin N)) (hv₂ : ‖v₂‖ ≤ 1)
    (v₁ : EuclideanSpace ℝ (Fin (4 * (k0 + 1)))) (hv₁ : ‖v₁‖ ≤ 1) (s : I) :
    let t : ℝ := 2 * s.1 - 1; let w₂ := mspinWhitneyScale (v₂, v₁)
    let u₀ := soActVec (rowShiftRot N k0)
      (radialScale 1 ‖w₂‖ |t| • snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t)
    let w₂' := radialScale 1 ‖v₂‖ |t| • snocPad (by omega : N + 1 ≤ N + 2) v₂ t
    let u₁ := mspinWhitneyScale (w₂', v₁)
    (‖u₀‖ ≤ 1 ∧ ‖u₁‖ ≤ 1) ∧ ((‖v₁‖ = 1 ∨ ‖v₂‖ = 1 ∨ s = 0 ∨ s = 1) → ‖u₀‖ = 1 ∧ ‖u₁‖ = 1) := by
  intro t w₂ u₀ w₂' u₁
  have hu₀ : ‖u₀‖ = min 1 (Real.sqrt (max ‖v₂‖ ‖v₁‖ ^ 2 + t ^ 2)) := by
    rw [norm_soActVec, norm_radialScale_snocPad_one, norm_mspinWhitneyScale]
  have hu₁ : ‖u₁‖ = max (min 1 (Real.sqrt (‖v₂‖ ^ 2 + t ^ 2))) ‖v₁‖ := by
    rw [norm_mspinWhitneyScale, norm_radialScale_snocPad_one]
  refine ⟨⟨hu₀ ▸ min_le_left _ _, hu₁ ▸ max_le (min_le_left _ _) hv₁⟩, fun hbd => ?_⟩
  have h1_u₀ : 1 ≤ Real.sqrt (max ‖v₂‖ ‖v₁‖ ^ 2 + t ^ 2) → ‖u₀‖ = 1 := fun h => by rw [hu₀, min_eq_left h]
  rcases hbd with h1 | h2 | rfl | rfl
  · refine ⟨h1_u₀ ?_, by rw [hu₁, h1]; exact max_eq_right (min_le_left _ _)⟩
    rw [max_eq_right (hv₂.trans h1.symm.le), h1, one_pow]; exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
  · have hsq1 : 1 ≤ Real.sqrt (‖v₂‖ ^ 2 + t ^ 2) := by rw [h2, one_pow]; exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
    refine ⟨h1_u₀ (by rw [max_eq_left (hv₁.trans h2.symm.le)]; exact hsq1), by rw [hu₁, min_eq_left hsq1, max_eq_left hv₁]⟩
  · have ht : t ^ 2 = 1 := by dsimp only [t]; norm_num
    exact ⟨h1_u₀ (by rw [ht]; exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (max ‖v₂‖ ‖v₁‖)]))),
      by rw [hu₁, min_eq_left (by rw [ht]; exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v₂‖]))), max_eq_left hv₁]⟩
  · have ht : t ^ 2 = 1 := by dsimp only [t]; norm_num
    exact ⟨h1_u₀ (by rw [ht]; exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (max ‖v₂‖ ‖v₁‖)]))),
      by rw [hu₁, min_eq_left (by rw [ht]; exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v₂‖]))), max_eq_left hv₁]⟩

lemma compactT2_diskBundle_spin' (k N m : ℕ) :
    CompactSpace (DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) ∧
    T2Space (DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) := by
  let θ := spinStructure k N m
  let P := PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N
  have : CompactSpace P := principalTotalHomeoProd.symm.compactSpace
  have : CompactSpace θ.B := isCompact_univ_iff.mp <| by
    rw [show (Set.univ : Set θ.B) = Set.range (Quotient.mk (MulAction.orbitRel (SpinGroup k) P)) from (Set.range_eq_univ.mpr Quotient.mk_surjective).symm]
    exact isCompact_range continuous_quotient_mk'
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let emb : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle → θ.B × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun d => (d.1.1, ⟨d.1.2.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact d.2⟩)
  have hemb_cont : Continuous emb :=
    ((Pullback.continuous_proj _ _ θ.map).comp continuous_subtype_val).prodMk <|
      Continuous.subtype_mk (continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
        ((Pullback.continuous_lift _ _ θ.map).comp continuous_subtype_val))) _
  have hemb_ind : IsInducing emb :=
    ((IsInducing.id.prodMap (isInducing_tautEmbed k N)).comp
      ((inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) θ.map).comp IsInducing.subtypeVal)).of_comp
      hemb_cont (continuous_fst.prodMk ((θ.map.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  have hemb_inj : Injective emb := fun d₁ d₂ h => by
    have h1 : d₁.1.1 = d₂.1.1 := congrArg Prod.fst h; have h2 : d₁.1.2.1 = d₂.1.2.1 := congrArg (fun p => p.2.1) h
    rcases d₁ with ⟨⟨b₁, ⟨v₁, hv₁⟩⟩, _⟩; rcases d₂ with ⟨⟨b₂, ⟨v₂, hv₂⟩⟩, _⟩; dsimp only at h1 h2; subst h1; subst h2; rfl
  have hcl : IsClosed (Set.range emb) := by
    have heq : Set.range emb = {p : θ.B × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 | (θ.map p.1).1 *ᵥ p.2.1.ofLp = p.2.1.ofLp} := by
      ext ⟨b, ⟨v, hv⟩⟩; constructor
      · rintro ⟨d, hd⟩; have h1 := congrArg Prod.fst hd; have h2 := congrArg (fun p => p.2.1) hd; subst h1; subst h2; exact d.1.2.2
      · intro hmul; exact ⟨⟨Bundle.TotalSpace.mk b ⟨v, hmul⟩, by change ‖v‖ ≤ 1; rwa [Metric.mem_closedBall, dist_zero_right] at hv⟩, rfl⟩
    rw [heq]
    have hvec : Continuous (fun p : θ.B × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 => p.2.1.ofLp) :=
      (EuclideanSpace.equiv (Fin N) ℝ).continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact isClosed_eq ((continuous_subtype_val.comp (θ.map.continuous.comp continuous_fst)).matrix_mulVec hvec) hvec
  exact ⟨isCompact_univ_iff.mp <| hemb_ind.isCompact_iff.mpr (by rw [Set.image_univ]; exact hcl.isCompact),
    (IsEmbedding.mk hemb_ind hemb_inj).t2Space⟩

lemma continuous_soActVec' {N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    Continuous (soActVec A) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp ((continuous_const (y := A.1)).matrix_mulVec (EuclideanSpace.equiv (Fin N) ℝ).continuous)

lemma continuous_radialScale1_snocPad {α : Type*} [TopologicalSpace α] {N N' : ℕ}
    (hNN' : N + 1 ≤ N') {v : α → EuclideanSpace ℝ (Fin N)} {r : α → ℝ} (hv : Continuous v) (hr : Continuous r) :
    Continuous (fun x => radialScale 1 ‖v x‖ |r x| • snocPad hNN' (v x) (r x)) := by
  have hsn_c : Continuous (fun x => snocPad hNN' (v x) (r x)) :=
    (EuclideanSpace.equiv (Fin N') ℝ).symm.continuous.comp <| continuous_pi fun i => by
      by_cases hi : i.1 < N + 1
      · by_cases hiN : i.1 < N
        · exact ((EuclideanSpace.proj ⟨i.1, hiN⟩).continuous.comp hv).congr fun x => by
            change v x ⟨i.1, hiN⟩ = if h : i.1 < N + 1 then Fin.snoc (α := fun _ => ℝ) (fun a => v x a) (r x) ⟨i.1, h⟩ else 0; rw [dif_pos hi]; simp [Fin.snoc, hiN]
        · exact hr.congr fun x => by
            change r x = if h : i.1 < N + 1 then Fin.snoc (α := fun _ => ℝ) (fun a => v x a) (r x) ⟨i.1, h⟩ else 0; rw [dif_pos hi]; simp [Fin.snoc, hiN]
      · exact (continuous_const (y := (0 : ℝ))).congr fun x => by
          change (0 : ℝ) = if h : i.1 < N + 1 then Fin.snoc (α := fun _ => ℝ) (fun a => v x a) (r x) ⟨i.1, h⟩ else 0; rw [dif_neg hi]
  have hd_c : Continuous (fun x => Real.sqrt (‖v x‖ ^ 2 + |r x| ^ 2)) := Real.continuous_sqrt.comp ((hv.norm.pow 2).add (hr.abs.pow 2))
  rw [continuous_iff_continuousAt]; intro x
  by_cases h0 : Real.sqrt (‖v x‖ ^ 2 + |r x| ^ 2) = 0
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hval0 : radialScale 1 ‖v x‖ |r x| • snocPad hNN' (v x) (r x) = 0 := by dsimp only [radialScale]; rw [if_pos h0, zero_smul]
    have hev : ∀ᶠ y in 𝓝 x, |Real.sqrt (‖v y‖ ^ 2 + |r y| ^ 2)| < ε :=
      (Metric.tendsto_nhds.mp hd_c.continuousAt ε hε).mono fun y hy => by dsimp only at hy; rw [Real.dist_eq, h0, sub_zero] at hy; exact hy
    exact hev.mono fun y hy => by
      rw [hval0, dist_zero_right]
      have hnorm : ‖radialScale 1 ‖v y‖ |r y| • snocPad hNN' (v y) (r y)‖ = min 1 (Real.sqrt (‖v y‖ ^ 2 + |r y| ^ 2)) := by
        have hsn : ‖snocPad hNN' (v y) (r y)‖ = Real.sqrt (‖v y‖ ^ 2 + |r y| ^ 2) := by rw [← Real.sqrt_sq (norm_nonneg _), snocPad_norm_sq, sq_abs]
        rw [norm_smul, hsn]; dsimp only [radialScale]; simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
        split_ifs with h'
        · rw [h', norm_zero, zero_mul, min_eq_right zero_le_one]
        · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)), div_mul_cancel₀ _ h']
      rw [hnorm]; exact lt_of_le_of_lt ((min_le_right _ _).trans (le_abs_self _)) hy
  · have hopen : ∀ᶠ y in 𝓝 x, Real.sqrt (‖v y‖ ^ 2 + |r y| ^ 2) ≠ 0 := hd_c.continuousAt.eventually_ne h0
    have hcont_at : ContinuousAt (fun y => (min 1 (Real.sqrt (‖v y‖ ^ 2 + |r y| ^ 2)) / Real.sqrt (‖v y‖ ^ 2 + |r y| ^ 2)) • snocPad hNN' (v y) (r y)) x :=
      ((continuous_const.min hd_c).continuousAt.div hd_c.continuousAt h0).smul hsn_c.continuousAt
    exact hcont_at.congr (hopen.mono fun y hy => by dsimp only [radialScale]; simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, if_neg hy])

lemma mspinWhitneySmashAux_base (k N m k0 : ℕ) :
    mspinWhitneySmashAux k N m k0
      (halfSmashBasepoint (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) =
      mthetaBase (spinStructure (k + 4) (N + 4 * (k0 + 1)) m) := rfl

/-- Sanity check: `stepMidBlend` at `τ = 0` and `τ = 1` recovers its two endpoints. -/
theorem stepMidBlend_sanity (u₀ u₁ : EuclideanSpace ℝ (Fin 4)) :
    stepMidBlend 0 u₀ u₁ = u₀ ∧ stepMidBlend 1 u₀ u₁ = u₁ :=
  ⟨stepMidBlend_zero u₀ u₁, stepMidBlend_one u₀ u₁⟩

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
