/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareWave

/-!
# Glued-Diagram Fubini Factorization for the 4D Wick Square `:φ²:`

Proves the Fubini factorization of each glued loop-free Wick pairing `(D₁, D₂)` for
`Θ(u) ++ v` into an `r`-particle on-shell Fock-space inner product:

- `revPartialLFDiagram` & `intWickKernel_rev_timeReflect`: Euclidean time-reflection + reversal
  equivariance of the internal propagator kernel;
- `integrable_wickSquareWavePart_mul`: `L¹` integrability of products of `r`-particle wavefunctions
  with respect to `onShellMeasure m^{\otimes r}` (from the order-`(2 n + 6 r)` Taylor bound);
- `wickSquare_glue_integral_eq`: exact Fubini factorization of a glued diagram `(D₁, D₂)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal ENNReal

noncomputable section

/-! ### Section 1: Reversal Equivariance and Measure-Preserving `(x, y)` Split -/

lemma heatKernelProp4D_timeReflect (m : ℝ) (z : Momentum) :
    heatKernelProp4D m (timeReflect4D z) = heatKernelProp4D m z := by
  unfold heatKernelProp4D eucNormSq timeReflect4D; simp

/-- Reversal equivalence on `PartialLFDiagram n r` induced by `Fin.revPerm` on vertices. -/
def revPartialLFDiagram {n r : ℕ} : PartialLFDiagram n r ≃ PartialLFDiagram n r :=
  let τ : Equiv.Perm (Fin n × Fin 2) := (Fin.revPerm (n := n)).prodCongr (Equiv.refl (Fin 2))
  have hτ_inv : ∀ e, τ (τ e) = e := fun ⟨i, a⟩ => by simp [τ]
  let hmap (D : PartialLFDiagram n r) : PartialLFDiagram n r :=
    { emb := D.emb.trans τ.toEmbedding
      inv := τ * D.inv * τ
      inv_invol := fun e => by simp [Equiv.Perm.mul_apply, hτ_inv, D.inv_invol]
      inv_fix_range := fun j => by
        change τ (D.inv (τ (τ (D.emb j)))) = τ (D.emb j)
        rw [hτ_inv, D.inv_fix_range]
      inv_loopfree := fun e hnot => by
        have hnot' : τ e ∉ Set.range D.emb := fun ⟨j, hj⟩ =>
          hnot ⟨j, by change τ (D.emb j) = e; rw [hj, hτ_inv]⟩
        change (τ (D.inv (τ e))).1 ≠ e.1
        intro heq
        have h1 : (D.inv (τ e)).1 = (τ e).1 := by
          have := congrArg Fin.revPerm heq
          simpa [τ] using this
        exact D.inv_loopfree (τ e) hnot' h1 }
  { toFun := hmap
    invFun := hmap
    left_inv := fun D => PartialLFDiagram.ext
      (Function.Embedding.ext fun j => by dsimp only [hmap]; exact hτ_inv _)
      (Equiv.ext fun e => by dsimp only [hmap]; simp only [Equiv.Perm.mul_apply, hτ_inv])
    right_inv := fun D => PartialLFDiagram.ext
      (Function.Embedding.ext fun j => by dsimp only [hmap]; exact hτ_inv _)
      (Equiv.ext fun e => by dsimp only [hmap]; simp only [Equiv.Perm.mul_apply, hτ_inv]) }

lemma intWickKernel_rev_timeReflect (m : ℝ) {n r : ℕ} (D : PartialLFDiagram n r) (x : Fin n → Momentum) :
    intWickKernel m D (fun i => timeReflect4D (x (Fin.revPerm i))) =
      intWickKernel m (revPartialLFDiagram D) x := by
  let τ : Equiv.Perm (Fin n × Fin 2) := (Fin.revPerm (n := n)).prodCongr (Equiv.refl (Fin 2))
  have hτ_inv : ∀ e, τ (τ e) = e := fun ⟨i, a⟩ => by simp [τ]
  let D' := revPartialLFDiagram D
  let eMap : Fin n × Fin 2 → Fin n × Fin 2 := fun e =>
    if (τ e).1 < (D.inv (τ e)).1 then τ e else D.inv (τ e)
  unfold intWickKernel
  refine (Finset.prod_bij (fun e _ => eMap e) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun f hf => ?_)
      (fun e he => ?_)).symm
  · have he_lt : e.1 < (D'.inv e).1 := (Finset.mem_filter.mp he).2
    have he_ne : e.1 ≠ (D'.inv e).1 := he_lt.ne
    have hτe_ne : (τ e).1 ≠ (D.inv (τ e)).1 := by
      intro hEq; apply he_ne
      have h1 : (D'.inv e).1 = (τ (D.inv (τ e))).1 := rfl
      rw [h1]; change e.1 = Fin.revPerm (D.inv (τ e)).1
      rw [← hEq]; simp [τ]
    dsimp only [eMap]; split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [D.inv_invol (τ e)]; exact (lt_or_gt_of_ne hτe_ne.symm).resolve_right hlt
  · have hc (e : Fin n × Fin 2) : eMap e = τ e ∨ eMap e = D.inv (τ e) := by
      dsimp only [eMap]; split_ifs; exact Or.inl rfl; exact Or.inr rfl
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    rcases hc e₁ with h1c | h1c <;> rcases hc e₂ with h2c | h2c
    · rw [h1c, h2c] at h; exact τ.injective h
    · exfalso; rw [h1c, h2c] at h
      have hp : D'.inv e₂ = e₁ := by change τ (D.inv (τ e₂)) = e₁; rw [← h, hτ_inv]
      have hp' : D'.inv e₁ = e₂ := by rw [← hp, D'.inv_invol]
      rw [hp'] at h1; rw [hp] at h2; exact lt_asymm h1 h2
    · exfalso; rw [h1c, h2c] at h
      have hp : D'.inv e₁ = e₂ := by change τ (D.inv (τ e₁)) = e₂; rw [h, hτ_inv]
      have hp' : D'.inv e₂ = e₁ := by rw [← hp, D'.inv_invol]
      rw [hp] at h1; rw [hp'] at h2; exact lt_asymm h1 h2
    · rw [h1c, h2c] at h; exact τ.injective (D.inv.injective h)
  · have hf_lt : f.1 < (D.inv f).1 := (Finset.mem_filter.mp hf).2
    by_cases h : (τ f).1 < (D'.inv (τ f)).1
    · refine ⟨τ f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
      dsimp only [eMap]; rw [hτ_inv, if_pos hf_lt]
    · refine ⟨τ (D.inv f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hrev : D'.inv (τ (D.inv f)) = τ f := by
          change τ (D.inv (τ (τ (D.inv f)))) = τ f; rw [hτ_inv, D.inv_invol]
        rw [hrev]
        have hne : (τ (D.inv f)).1 ≠ (τ f).1 := fun hEq => hf_lt.ne' (by
          have := congrArg Fin.revPerm hEq; simpa [τ] using this)
        have hpe2 : D'.inv (τ f) = τ (D.inv f) := by
          change τ (D.inv (τ (τ f))) = _; rw [hτ_inv]
        rw [hpe2] at h; exact (lt_or_gt_of_ne hne).resolve_right h
      · dsimp only [eMap]; rw [hτ_inv, D.inv_invol, if_neg (not_lt.mpr hf_lt.le)]
  · have htr (a b : Momentum) : heatKernelProp4D m (timeReflect4D a - timeReflect4D b) = heatKernelProp4D m (a - b) := by
      rw [show timeReflect4D a - timeReflect4D b = timeReflect4D (a - b) by
        ext μ; fin_cases μ
        · simp [timeReflect4D]; ring
        all_goals simp [timeReflect4D], heatKernelProp4D_timeReflect]
    have hD' (e : Fin n × Fin 2) : Fin.revPerm (D.inv (τ e)).1 = (D'.inv e).1 := rfl
    have hτ1 (e : Fin n × Fin 2) : Fin.revPerm (τ e).1 = e.1 := by simp [τ]
    dsimp only [eMap]; split_ifs with hlt
    · rw [htr, hτ1, hD']
    · rw [D.inv_invol, htr, hD', hτ1, ← neg_sub, heatKernelProp4D_neg]

/-- Measure-preserving equivalence splitting `Fin (n₁ + n₂) → Momentum` into `(x, y)` with
reversal and Euclidean time reflection applied to the left block `x`. -/
private def splitReflectEquiv (n₁ n₂ : ℕ) :
    ((Fin n₁ → Momentum) × (Fin n₂ → Momentum)) ≃ᵐ (Fin (n₁ + n₂) → Momentum) :=
  let eRev : (Fin n₁ → Momentum) ≃ᵐ (Fin n₁ → Momentum) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n₁ => Momentum) (Fin.revPerm (n := n₁))
  let eRef : (Fin n₁ → Momentum) ≃ᵐ (Fin n₁ → Momentum) :=
    MeasurableEquiv.piCongrRight fun _ : Fin n₁ => timeReflectCLE.toHomeomorph.toMeasurableEquiv
  let eSum : ((Fin n₁ → Momentum) × (Fin n₂ → Momentum)) ≃ᵐ (Fin n₁ ⊕ Fin n₂ → Momentum) :=
    (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n₁ ⊕ Fin n₂ => Momentum).symm
  let eFin : (Fin n₁ ⊕ Fin n₂ → Momentum) ≃ᵐ (Fin (n₁ + n₂) → Momentum) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) => Momentum) finSumFinEquiv
  ((eRev.trans eRef).prodCongr (MeasurableEquiv.refl _)).trans (eSum.trans eFin)

private lemma splitReflectEquiv_apply {n₁ n₂ : ℕ} (x : Fin n₁ → Momentum) (y : Fin n₂ → Momentum) :
    splitReflectEquiv n₁ n₂ (x, y) = Fin.append (fun i => timeReflect4D (x (Fin.revPerm i))) y := by
  funext k
  rcases finSumFinEquiv.surjective k with ⟨a | b, rfl⟩
  · have ha : finSumFinEquiv (Sum.inl a) = Fin.castAdd n₂ a := rfl
    rw [ha, Fin.append_left]
    let g := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n₁ ⊕ Fin n₂ => Momentum).symm
      (MeasurableEquiv.piCongrRight (fun _ : Fin n₁ => timeReflectCLE.toHomeomorph.toMeasurableEquiv)
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n₁ => Momentum) (Fin.revPerm (n := n₁)) x), y)
    have h1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) => Momentum) finSumFinEquiv g)
        (finSumFinEquiv (Sum.inl a)) = g (Sum.inl a) := by
      simpa [MeasurableEquiv.piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (P := fun _ => Momentum) finSumFinEquiv g (Sum.inl a)
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) => Momentum) finSumFinEquiv g)
        (finSumFinEquiv (Sum.inl a)) = _
    rw [h1]
    have h2 : g (Sum.inl a) =
        timeReflect4D (MeasurableEquiv.piCongrLeft (fun _ : Fin n₁ => Momentum) (Fin.revPerm (n := n₁)) x a) := rfl
    rw [h2]
    have h3 : MeasurableEquiv.piCongrLeft (fun _ : Fin n₁ => Momentum) (Fin.revPerm (n := n₁)) x
        (Fin.revPerm (Fin.revPerm a)) = x (Fin.revPerm a) := by
      simpa [MeasurableEquiv.piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (P := fun _ => Momentum) (Fin.revPerm (n := n₁)) x (Fin.revPerm a)
    have hrev_inv : Fin.revPerm (Fin.revPerm a) = a := by simp [Fin.revPerm]
    rw [hrev_inv] at h3; rw [h3]
  · have hb : finSumFinEquiv (Sum.inr b) = Fin.natAdd n₁ b := rfl
    rw [hb, Fin.append_right]
    let g := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n₁ ⊕ Fin n₂ => Momentum).symm
      (MeasurableEquiv.piCongrRight (fun _ : Fin n₁ => timeReflectCLE.toHomeomorph.toMeasurableEquiv)
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n₁ => Momentum) (Fin.revPerm (n := n₁)) x), y)
    have h1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) => Momentum) finSumFinEquiv g)
        (finSumFinEquiv (Sum.inr b)) = g (Sum.inr b) := by
      simpa [MeasurableEquiv.piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (P := fun _ => Momentum) finSumFinEquiv g (Sum.inr b)
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) => Momentum) finSumFinEquiv g)
        (finSumFinEquiv (Sum.inr b)) = y b
    rw [h1]; rfl

private lemma measurePreserving_splitReflectEquiv (n₁ n₂ : ℕ) :
    MeasurePreserving (splitReflectEquiv n₁ n₂) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n₁ => Momentum) (Fin.revPerm (n := n₁)))
      volume volume := by
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n₁ => (volume : Measure Momentum)) (Fin.revPerm (n := n₁))
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n₁ => timeReflectCLE.toHomeomorph.toMeasurableEquiv)
      volume volume := by
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_pi (fun _ : Fin n₁ => (volume : Measure Momentum))
      (fun _ : Fin n₁ => (volume : Measure Momentum)) fun _ => measurePreserving_timeReflect4D
  have h3 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n₁ ⊕ Fin n₂ => Momentum).symm
      (volume.prod volume) (Measure.pi fun _ : Fin n₁ ⊕ Fin n₂ => (volume : Measure Momentum)) := by
    have h := (MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin n₁ ⊕ Fin n₂ => (volume : Measure Momentum))).symm
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n₁ ⊕ Fin n₂ => Momentum)
    simpa only [volume_pi] using h
  have h4 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) => Momentum) finSumFinEquiv)
      (Measure.pi fun _ : Fin n₁ ⊕ Fin n₂ => (volume : Measure Momentum)) volume := by
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (n₁ + n₂) => (volume : Measure Momentum)) finSumFinEquiv
  exact h4.comp (h3.comp ((h2.comp h1).prod (MeasurePreserving.id volume)))

/-! ### Section 2: Measurability, Integrability, and Glued-Diagram Fubini Factorization -/

/-- Open set of configurations where all internal edges of `D` are non-coinciding. -/
private def intNonCoincSet {n r : ℕ} (D : PartialLFDiagram n r) : Set (Fin n → Momentum) :=
  ⋂ e ∈ intPairsOf D, {x | x e.1 - x (D.inv e).1 ≠ 0}

private lemma isOpen_intNonCoincSet {n r : ℕ} (D : PartialLFDiagram n r) :
    IsOpen (intNonCoincSet D) :=
  isOpen_biInter_finset fun e _ =>
    isOpen_ne.preimage ((continuous_apply e.1).sub (continuous_apply (D.inv e).1))

/-- Integrand of `wickSquareWavePart m u D p`. -/
private def waveIntegrand (m : ℝ) (u : OrderedOSWord) {r : ℕ}
    (D : PartialLFDiagram u.1.length r) (x : Fin u.1.length → Momentum) (p : Fin r → Fin 3 → ℝ) : ℂ :=
  prodSchwartz (fun i : Fin u.1.length => (u.1[i.1]).1) x * (intWickKernel m D x : ℂ) * crossPhase m D x p

private lemma continuousOn_waveIntegrand (m : ℝ) (u : OrderedOSWord) {r : ℕ}
    (D : PartialLFDiagram u.1.length r) :
    ContinuousOn (Function.uncurry (waveIntegrand m u D)) (intNonCoincSet D ×ˢ Set.univ) := by
  let Φu : SchwartzConfig u.1.length := prodSchwartz fun i : Fin u.1.length => (u.1[i.1]).1
  refine ((Φu.continuous.comp continuous_fst).continuousOn.mul ?_).mul ?_
  · refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine continuousOn_finsetProd _ fun e he =>
      (continuousOn_heatKernelProp4D m).comp
        ((((continuous_apply e.1).comp continuous_fst).sub
          ((continuous_apply (D.inv e).1).comp continuous_fst)).continuousOn)
        fun ⟨x, _⟩ hx => Set.mem_iInter₂.mp hx.1 e he
  · refine continuousOn_finsetProd _ fun j _ => ?_
    have hω : Continuous fun z : (Fin u.1.length → Momentum) × (Fin r → Fin 3 → ℝ) => omegaMass m (z.2 j) := by
      unfold omegaMass massShellEnergy; fun_prop
    have h1 : Continuous fun z : (Fin u.1.length → Momentum) × (Fin r → Fin 3 → ℝ) =>
        ((Real.exp (-omegaMass m (z.2 j) * z.1 (D.emb j).1 0) : ℝ) : ℂ) *
          Complex.exp (-I * ((z.2 j 0 * z.1 (D.emb j).1 1 + z.2 j 1 * z.1 (D.emb j).1 2 +
            z.2 j 2 * z.1 (D.emb j).1 3 : ℝ) : ℂ)) := by fun_prop
    exact h1.continuousOn

private lemma waveIntegrand_eq_zero_of_notMem (m : ℝ) (u : OrderedOSWord) {r : ℕ}
    (D : PartialLFDiagram u.1.length r) {x : Fin u.1.length → Momentum} (hx : x ∉ intNonCoincSet D)
    (p : Fin r → Fin 3 → ℝ) :
    waveIntegrand m u D x p = 0 := by
  simp only [intNonCoincSet, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨e, he, heq⟩ := hx
  have hne : e.1 ≠ (D.inv e).1 := (D.inv_loopfree e (not_mem_range_of_mem_intPairsOf D he)).symm
  have h0 := orderedPositiveSupport_le_zeroAtCoincidences u.1.length u.2 e.1 (D.inv e).1 hne x (sub_eq_zero.mp heq) 0
  have hΦ0 : prodSchwartz (fun i : Fin u.1.length => (u.1[i.1]).1) x = 0 := by
    have hev := congrFun (congrArg DFunLike.coe h0) Fin.elim0
    simpa [iteratedFDeriv_zero_apply] using hev
  simp [waveIntegrand, hΦ0]

private lemma aestronglyMeasurable_wickSquareWavePart {m : ℝ} (hm : 0 < m) (u : OrderedOSWord) {r : ℕ}
    (D : PartialLFDiagram u.1.length r) :
    AEStronglyMeasurable (wickSquareWavePart m u D) (Measure.pi fun _ : Fin r => onShellMeasure m) := by
  let μr : Measure (Fin r → Fin 3 → ℝ) := Measure.pi fun _ : Fin r => onShellMeasure m
  have : SigmaFinite (onShellMeasure m) := by
    unfold onShellMeasure lorentzInvMeasure
    exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  let S : Set ((Fin u.1.length → Momentum) × (Fin r → Fin 3 → ℝ)) := intNonCoincSet D ×ˢ Set.univ
  have hS : MeasurableSet S := (isOpen_intNonCoincSet D).measurableSet.prod MeasurableSet.univ
  have hind : Function.uncurry (waveIntegrand m u D) = S.indicator (Function.uncurry (waveIntegrand m u D)) :=
    funext fun ⟨x, p⟩ => by
      by_cases hx : x ∈ intNonCoincSet D
      · rw [Set.indicator_of_mem (show (x, p) ∈ S from ⟨hx, Set.mem_univ _⟩)]
      · rw [Set.indicator_of_notMem fun h => hx h.1, Function.uncurry_apply_pair,
          waveIntegrand_eq_zero_of_notMem m u D hx]
  have hmeas : AEStronglyMeasurable (Function.uncurry (waveIntegrand m u D)) (volume.prod μr) := by
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff hS).mpr ((continuousOn_waveIntegrand m u D).aestronglyMeasurable hS)
  obtain ⟨Cu, _, hCu⟩ := norm_wickSquareWavePart_integrand_le hm u D
  have hint_p : Integrable (fun p : Fin r → Fin 3 → ℝ => ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) μr :=
    Integrable.fintype_prod (f := fun (_ : Fin r) (q : Fin 3 → ℝ) => (omegaMass m q)⁻¹ ^ 6)
      fun _ => integrable_inv_omegaMass_pow_six hm
  have hint : Integrable (Function.uncurry (waveIntegrand m u D)) (volume.prod μr) := by
    refine (((integrable_inv_one_add_config u.1.length).mul_prod hint_p).const_mul Cu).mono' hmeas
      (ae_of_all _ fun ⟨x, p⟩ => ?_)
    have h1 := hCu x p; change ‖waveIntegrand m u D x p‖ ≤ _; dsimp only [waveIntegrand]; linarith
  have h1 : AEStronglyMeasurable (fun p : Fin r → Fin 3 → ℝ => ∫ x : Fin u.1.length → Momentum, waveIntegrand m u D x p) μr :=
    hint.integral_prod_right.aestronglyMeasurable
  exact h1

private lemma aestronglyMeasurable_waveIntegrand_prod (m : ℝ) (u v : OrderedOSWord) {r : ℕ}
    (D₁ : PartialLFDiagram u.1.length r) (D₂ : PartialLFDiagram v.1.length r) :
    AEStronglyMeasurable
      (fun z : ((Fin u.1.length → Momentum) × (Fin v.1.length → Momentum)) × (Fin r → Fin 3 → ℝ) =>
        star (waveIntegrand m u D₁ z.1.1 z.2) * waveIntegrand m v D₂ z.1.2 z.2)
      ((volume.prod volume).prod (Measure.pi fun _ : Fin r => onShellMeasure m)) := by
  let S : Set (((Fin u.1.length → Momentum) × (Fin v.1.length → Momentum)) × (Fin r → Fin 3 → ℝ)) :=
    (intNonCoincSet D₁ ×ˢ intNonCoincSet D₂) ×ˢ Set.univ
  have hS : MeasurableSet S :=
    ((isOpen_intNonCoincSet D₁).measurableSet.prod (isOpen_intNonCoincSet D₂).measurableSet).prod MeasurableSet.univ
  let gA : ((Fin u.1.length → Momentum) × (Fin v.1.length → Momentum)) × (Fin r → Fin 3 → ℝ) → ℂ :=
    Function.uncurry (waveIntegrand m u D₁) ∘ fun z => (z.1.1, z.2)
  let gB : ((Fin u.1.length → Momentum) × (Fin v.1.length → Momentum)) × (Fin r → Fin 3 → ℝ) → ℂ :=
    Function.uncurry (waveIntegrand m v D₂) ∘ fun z => (z.1.2, z.2)
  have hA : ContinuousOn gA S :=
    (continuousOn_waveIntegrand m u D₁).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun ⟨⟨x, _⟩, _⟩ hz => ⟨hz.1.1, Set.mem_univ _⟩
  have hB : ContinuousOn gB S :=
    (continuousOn_waveIntegrand m v D₂).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun ⟨⟨_, y⟩, _⟩ hz => ⟨hz.1.2, Set.mem_univ _⟩
  have hcont : ContinuousOn (fun z => star (gA z) * gB z) S :=
    (continuous_star.continuousOn.comp hA (Set.mapsTo_univ _ _)).mul hB
  have hind : (fun z => star (gA z) * gB z) = S.indicator (fun z => star (gA z) * gB z) :=
    funext fun ⟨⟨x, y⟩, p⟩ => by
      by_cases hx : x ∈ intNonCoincSet D₁
      · by_cases hy : y ∈ intNonCoincSet D₂
        · rw [Set.indicator_of_mem (show ((x, y), p) ∈ S from ⟨⟨hx, hy⟩, Set.mem_univ _⟩)]
        · rw [Set.indicator_of_notMem fun h => hy h.1.2]; dsimp only [gB, Function.comp_apply, Function.uncurry_apply_pair]
          rw [waveIntegrand_eq_zero_of_notMem m v D₂ hy, mul_zero]
      · rw [Set.indicator_of_notMem fun h => hx h.1.1]; dsimp only [gA, Function.comp_apply, Function.uncurry_apply_pair]
        rw [waveIntegrand_eq_zero_of_notMem m u D₁ hx, star_zero, zero_mul]
  change AEStronglyMeasurable (fun z => star (gA z) * gB z) _
  rw [hind]
  exact (aestronglyMeasurable_indicator_iff hS).mpr (hcont.aestronglyMeasurable hS)

/-- Product of two `r`-particle Wick-square wavefunctions is `L¹`-integrable against
`onShellMeasure m^{\otimes r}`. -/
lemma integrable_wickSquareWavePart_mul {m : ℝ} (hm : 0 < m) (u v : OrderedOSWord) {r : ℕ}
    (D₁ : PartialLFDiagram u.1.length r) (D₂ : PartialLFDiagram v.1.length r) :
    Integrable (fun p : Fin r → Fin 3 → ℝ =>
      star (wickSquareWavePart m u D₁ p) * wickSquareWavePart m v D₂ p)
      (Measure.pi fun _ : Fin r => onShellMeasure m) := by
  let μr : Measure (Fin r → Fin 3 → ℝ) := Measure.pi fun _ : Fin r => onShellMeasure m
  have : SigmaFinite (onShellMeasure m) := by
    unfold onShellMeasure lorentzInvMeasure
    exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  obtain ⟨Cu, hCu_nn, hCu⟩ := norm_wickSquareWavePart_integrand_le hm u D₁
  obtain ⟨Cv, hCv_nn, hCv⟩ := norm_wickSquareWavePart_integrand_le hm v D₂
  let Iu : ℝ := ∫ x : Fin u.1.length → Momentum, ∏ k : Fin u.1.length, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2
  let Iv : ℝ := ∫ y : Fin v.1.length → Momentum, ∏ k : Fin v.1.length, ∏ μ : Fin 4, (1 + |y k μ|)⁻¹ ^ 2
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have hIv_nn : 0 ≤ Iv := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have hbd_u (p : Fin r → Fin 3 → ℝ) :
      ‖wickSquareWavePart m u D₁ p‖ ≤ Cu * Iu * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom := ((integrable_inv_one_add_config u.1.length).const_mul (Cu * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom (ae_of_all _ fun x => ?_)).trans_eq ?_
    · have h1 := hCu x p; linarith
    · rw [integral_const_mul]; dsimp only [Iu]; ring
  have hbd_v (p : Fin r → Fin 3 → ℝ) :
      ‖wickSquareWavePart m v D₂ p‖ ≤ Cv * Iv * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom := ((integrable_inv_one_add_config v.1.length).const_mul (Cv * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom (ae_of_all _ fun y => ?_)).trans_eq ?_
    · have h1 := hCv y p; linarith
    · rw [integral_const_mul]; dsimp only [Iv]; ring
  have hint_p : Integrable (fun p : Fin r → Fin 3 → ℝ => ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 12) μr :=
    Integrable.fintype_prod (f := fun (_ : Fin r) (q : Fin 3 → ℝ) => (omegaMass m q)⁻¹ ^ 12)
      fun _ => integrable_inv_omegaMass_pow_twelve hm
  have hmeas : AEStronglyMeasurable (fun p : Fin r → Fin 3 → ℝ =>
      star (wickSquareWavePart m u D₁ p) * wickSquareWavePart m v D₂ p) μr :=
    (aestronglyMeasurable_wickSquareWavePart hm u D₁).star.mul (aestronglyMeasurable_wickSquareWavePart hm v D₂)
  refine (hint_p.const_mul (Cu * Iu * (Cv * Iv))).mono' hmeas (ae_of_all _ fun p => ?_)
  rw [norm_mul, norm_star]
  calc ‖wickSquareWavePart m u D₁ p‖ * ‖wickSquareWavePart m v D₂ p‖
      ≤ (Cu * Iu * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) *
        (Cv * Iv * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) :=
        mul_le_mul (hbd_u p) (hbd_v p) (norm_nonneg _) (by positivity)
    _ = Cu * Iu * (Cv * Iv) * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 12 := by
        have h12 : (∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) * (∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) =
            ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 12 := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => by ring
        rw [← h12]; ring

/-- Splitting the glued kernel into left internal, right internal, and `r` cross propagators. -/
private lemma wickSquareKernel_glue_split (m : ℝ) {n₁ n₂ r : ℕ}
    (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    (x : Fin n₁ → Momentum) (y : Fin n₂ → Momentum) :
    wickSquareKernel m (glueDiagrams D₁ D₂)
        (Fin.append (fun i => timeReflect4D (x (Fin.revPerm i))) y) =
      intWickKernel m (revPartialLFDiagram D₁) x * intWickKernel m D₂ y *
        ∏ j : Fin r, heatKernelProp4D m (y (D₂.emb j).1 - timeReflect4D (x ((revPartialLFDiagram D₁).emb j).1)) := by
  let D₁' := revPartialLFDiagram D₁
  unfold wickSquareKernel
  rw [lfPairsOf_glueDiagrams]
  have hd1 : Disjoint ((intPairsOf D₁).image (leftHalf n₁ n₂))
      ((intPairsOf D₂).image (rightHalf n₁ n₂) ∪ Finset.univ.image fun j : Fin r => leftHalf n₁ n₂ (D₁.emb j)) := by
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp h2
      have := congrArg (fun p => p.1.1) hEq; simp [leftHalf, rightHalf] at this; omega
    · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp h2
      have hja : D₁.emb j = a := Prod.ext (Fin.ext (by simpa [leftHalf] using congrArg (fun p => p.1.1) hEq))
        (congrArg (fun p : Fin (n₁ + n₂) × Fin 2 => p.2) hEq)
      exact not_mem_range_of_mem_intPairsOf D₁ ha ⟨j, hja⟩
  have hd2 : Disjoint ((intPairsOf D₂).image (rightHalf n₁ n₂))
      (Finset.univ.image fun j : Fin r => leftHalf n₁ n₂ (D₁.emb j)) :=
    Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp h2
      have := congrArg (fun p => p.1.1) hEq; simp [leftHalf, rightHalf] at this; omega
  have hinjL : Function.Injective (leftHalf n₁ n₂) := fun a b h =>
    Prod.ext (Fin.ext (by simpa [leftHalf] using congrArg (fun p => p.1.1) h))
      (congrArg (fun p : Fin (n₁ + n₂) × Fin 2 => p.2) h)
  have hinjR : Function.Injective (rightHalf n₁ n₂) := fun a b h =>
    Prod.ext (Fin.ext (by have := congrArg (fun p => p.1.1) h; simp [rightHalf] at this; omega))
      (congrArg (fun p : Fin (n₁ + n₂) × Fin 2 => p.2) h)
  rw [Finset.prod_union hd1, Finset.prod_union hd2,
    Finset.prod_image (fun _ _ _ _ h => hinjL h),
    Finset.prod_image (fun _ _ _ _ h => hinjR h),
    Finset.prod_image (fun _ _ _ _ h => D₁.emb.injective (hinjL h)), ← mul_assoc]
  congr 1
  · congr 1
    · rw [← intWickKernel_rev_timeReflect m D₁ x]
      refine Finset.prod_congr rfl fun e he => ?_
      have hnot := not_mem_range_of_mem_intPairsOf D₁ he
      dsimp only
      rw [glueDiagrams_left_int D₁ D₂ hnot]
      simp only [leftHalf, Fin.append_left]
    · refine Finset.prod_congr rfl fun e he => ?_
      have hnot := not_mem_range_of_mem_intPairsOf D₂ he
      rw [glueDiagrams_right_int D₁ D₂ hnot]
      simp only [rightHalf, Fin.append_right]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [glueDiagrams_left_emb D₁ D₂ j]
    simp only [leftHalf, rightHalf, Fin.append_left, Fin.append_right]
    rw [← neg_sub, heatKernelProp4D_neg]
    have hrev_j : Fin.revPerm (D₁.emb j).1 = (D₁'.emb j).1 := rfl
    rw [hrev_j]

/-- Exact Fubini factorization of a single glued diagram `(D₁, D₂)` into the `r`-particle
on-shell inner product of `wickSquareWavePart`. -/
lemma wickSquare_glue_integral_eq {m : ℝ} (hm : 0 < m) (u v : OrderedOSWord) {r : ℕ}
    (D₁ : PartialLFDiagram u.1.length r) (D₂ : PartialLFDiagram v.1.length r) :
    let n₁ := u.1.length; let n₂ := v.1.length
    let f₁ : Fin n₁ → TestFn4D := fun i => thetaTestFn (u.1[n₁ - 1 - i.1]'(by omega)).1
    let f₂ : Fin n₂ → TestFn4D := fun j => (v.1[j.1]).1
    (∫ z : Fin (n₁ + n₂) → Momentum,
      prodSchwartz (Fin.append f₁ f₂) z * (wickSquareKernel m (glueDiagrams D₁ D₂) z : ℂ)) =
      (((2 * Real.pi)⁻¹ ^ (3 * r) : ℝ) : ℂ) *
        ∫ p : Fin r → Fin 3 → ℝ,
          star (wickSquareWavePart m u (revPartialLFDiagram D₁) p) * wickSquareWavePart m v D₂ p
          ∂(Measure.pi fun _ : Fin r => onShellMeasure m) := by
  intro n₁ n₂ f₁ f₂
  let D₁' := revPartialLFDiagram D₁
  let Φu : SchwartzConfig n₁ := prodSchwartz fun i : Fin n₁ => (u.1[i.1]).1
  let Φv : SchwartzConfig n₂ := prodSchwartz fun j : Fin n₂ => (v.1[j.1]).1
  let μr : Measure (Fin r → Fin 3 → ℝ) := Measure.pi fun _ : Fin r => onShellMeasure m
  have : SigmaFinite (onShellMeasure m) := by
    unfold onShellMeasure lorentzInvMeasure
    exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  rw [← (measurePreserving_splitReflectEquiv n₁ n₂).integral_comp']
  let Au : (Fin n₁ → Momentum) → (Fin r → Fin 3 → ℝ) → ℂ := waveIntegrand m u D₁'
  let Bv : (Fin n₂ → Momentum) → (Fin r → Fin 3 → ℝ) → ℂ := waveIntegrand m v D₂
  have hpt_xy (xy : (Fin n₁ → Momentum) × (Fin n₂ → Momentum)) :
      prodSchwartz (Fin.append f₁ f₂) (splitReflectEquiv n₁ n₂ xy) *
          (wickSquareKernel m (glueDiagrams D₁ D₂) (splitReflectEquiv n₁ n₂ xy) : ℂ) =
        (((2 * Real.pi)⁻¹ ^ (3 * r) : ℝ) : ℂ) * ∫ p : Fin r → Fin 3 → ℝ, star (Au xy.1 p) * Bv xy.2 p ∂μr := by
    rcases xy with ⟨x, y⟩
    rw [splitReflectEquiv_apply]
    have hprod_uv : prodSchwartz (Fin.append f₁ f₂) (Fin.append (fun i => timeReflect4D (x (Fin.revPerm i))) y) =
        star (Φu x) * Φv y := by
      change (∏ k : Fin (n₁ + n₂), _) = star (∏ i : Fin n₁, _) * ∏ j : Fin n₂, _
      rw [Fin.prod_univ_add]; congr 1
      · rw [star_prod]
        refine (Fintype.prod_equiv (Fin.revPerm (n := n₁)) _ _ fun i => ?_).symm
        rw [Fin.append_left, Fin.append_left]
        have hrev_idx : n₁ - 1 - (Fin.revPerm i).1 = i.1 := by change n₁ - 1 - (n₁ - (i.1 + 1)) = i.1; omega
        have hf1 : f₁ (Fin.revPerm i) = thetaTestFn (u.1[i.1]).1 := by
          dsimp only [f₁]; simp only [hrev_idx]
        rw [hf1, thetaTestFn_apply, show timeReflect4D (timeReflect4D (x (Fin.revPerm (Fin.revPerm i)))) = x i by
          have hrr : Fin.revPerm (Fin.revPerm i) = i := by simp [Fin.revPerm]
          rw [hrr]; ext μ; fin_cases μ <;> simp [timeReflect4D]]
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fin.append_right, Fin.append_right]
    rw [hprod_uv]
    by_cases hord : IsStrictlyOrderedPos x ∧ IsStrictlyOrderedPos y
    · obtain ⟨hx_ord, hy_ord⟩ := hord
      rw [wickSquareKernel_glue_split m D₁ D₂ x y, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod]
      let ψj : Fin r → (Fin 3 → ℝ) → ℂ := fun j pj =>
        star (((Real.exp (-omegaMass m pj * x (D₁'.emb j).1 0) : ℝ) : ℂ) *
            Complex.exp (-I * ((pj 0 * x (D₁'.emb j).1 1 + pj 1 * x (D₁'.emb j).1 2 +
              pj 2 * x (D₁'.emb j).1 3 : ℝ) : ℂ))) *
          (((Real.exp (-omegaMass m pj * y (D₂.emb j).1 0) : ℝ) : ℂ) *
            Complex.exp (-I * ((pj 0 * y (D₂.emb j).1 1 + pj 1 * y (D₂.emb j).1 2 +
              pj 2 * y (D₂.emb j).1 3 : ℝ) : ℂ)))
      have hcross_j (j : Fin r) :
          (heatKernelProp4D m (y (D₂.emb j).1 - timeReflect4D (x (D₁'.emb j).1)) : ℂ) =
            (((2 * Real.pi)⁻¹ ^ 3 : ℝ) : ℂ) * ∫ pj : Fin 3 → ℝ, ψj j pj ∂(onShellMeasure m) := by
        rw [← heatKernelProp4D_neg, neg_sub]
        have ht_neg : (timeReflect4D (x (D₁'.emb j).1) - y (D₂.emb j).1) 0 < 0 := by
          simp only [Pi.sub_apply, timeReflect4D, Matrix.cons_val_zero]
          linarith [hx_ord.1 (D₁'.emb j).1, hy_ord.1 (D₂.emb j).1]
        rw [heatKernelProp4D_eq_laplace hm ht_neg.ne]
        congr 1; refine integral_congr_ae (ae_of_all _ fun pj => ?_)
        have habs : |(timeReflect4D (x (D₁'.emb j).1) - y (D₂.emb j).1) 0| =
            x (D₁'.emb j).1 0 + y (D₂.emb j).1 0 := by
          rw [abs_of_neg ht_neg]; simp [timeReflect4D]; ring
        have hsp1 : (timeReflect4D (x (D₁'.emb j).1) - y (D₂.emb j).1) 1 =
            x (D₁'.emb j).1 1 - y (D₂.emb j).1 1 := by simp [timeReflect4D]
        have hsp2 : (timeReflect4D (x (D₁'.emb j).1) - y (D₂.emb j).1) 2 =
            x (D₁'.emb j).1 2 - y (D₂.emb j).1 2 := by simp [timeReflect4D]
        have hsp3 : (timeReflect4D (x (D₁'.emb j).1) - y (D₂.emb j).1) 3 =
            x (D₁'.emb j).1 3 - y (D₂.emb j).1 3 := by simp [timeReflect4D]
        dsimp only [ψj]
        rw [habs, hsp1, hsp2, hsp3, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
        push_cast; ring
      have hcross_prod : (∏ j : Fin r, (heatKernelProp4D m (y (D₂.emb j).1 - timeReflect4D (x (D₁'.emb j).1)) : ℂ)) =
          (((2 * Real.pi)⁻¹ ^ (3 * r) : ℝ) : ℂ) *
            ∫ p : Fin r → Fin 3 → ℝ, star (crossPhase m D₁' x p) * crossPhase m D₂ y p ∂μr := by
        simp_rw [hcross_j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Complex.ofReal_pow, ← pow_mul, ← MeasureTheory.integral_fintype_prod_eq_prod]
        congr 1; refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only; unfold crossPhase; rw [star_prod, ← Finset.prod_mul_distrib]
      rw [hcross_prod]
      have hpull : star (Φu x) * Φv y * ((intWickKernel m D₁' x : ℂ) * (intWickKernel m D₂ y : ℂ) *
          ((((2 * Real.pi)⁻¹ ^ (3 * r) : ℝ) : ℂ) *
            ∫ p : Fin r → Fin 3 → ℝ, star (crossPhase m D₁' x p) * crossPhase m D₂ y p ∂μr)) =
          (((2 * Real.pi)⁻¹ ^ (3 * r) : ℝ) : ℂ) *
            ∫ p : Fin r → Fin 3 → ℝ, star (Au x p) * Bv y p ∂μr := by
        have hconst : ∀ p : Fin r → Fin 3 → ℝ,
            star (Au x p) * Bv y p =
              (star (Φu x) * (intWickKernel m D₁' x : ℂ) * (Φv y * (intWickKernel m D₂ y : ℂ))) *
                (star (crossPhase m D₁' x p) * crossPhase m D₂ y p) := fun p => by
          dsimp only [Au, Bv, waveIntegrand, Φu, Φv]
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
        simp_rw [hconst, integral_const_mul]; ring
      exact hpull
    · rw [not_and_or] at hord
      rcases hord with hx_not | hy_not
      · have h0 : Φu x = 0 := u.2 x hx_not
        have hA0 (p : Fin r → Fin 3 → ℝ) : Au x p = 0 := by
          dsimp only [Au, waveIntegrand]; change Φu x * _ * _ = 0; rw [h0, zero_mul, zero_mul]
        simp [h0, hA0]
      · have h0 : Φv y = 0 := v.2 y hy_not
        have hB0 (p : Fin r → Fin 3 → ℝ) : Bv y p = 0 := by
          dsimp only [Bv, waveIntegrand]; change Φv y * _ * _ = 0; rw [h0, zero_mul, zero_mul]
        simp [h0, hB0]
  simp_rw [hpt_xy]
  rw [integral_const_mul]
  congr 1
  obtain ⟨Cu, hCu_nn, hCu⟩ := norm_wickSquareWavePart_integrand_le hm u D₁'
  obtain ⟨Cv, hCv_nn, hCv⟩ := norm_wickSquareWavePart_integrand_le hm v D₂
  have hmeas_joint : AEStronglyMeasurable
      (Function.uncurry fun (xy : (Fin n₁ → Momentum) × (Fin n₂ → Momentum)) (p : Fin r → Fin 3 → ℝ) =>
        star (Au xy.1 p) * Bv xy.2 p) ((volume.prod volume).prod μr) :=
    aestronglyMeasurable_waveIntegrand_prod m u v D₁' D₂
  have hint_p : Integrable (fun p : Fin r → Fin 3 → ℝ => ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 12) μr :=
    Integrable.fintype_prod (f := fun (_ : Fin r) (q : Fin 3 → ℝ) => (omegaMass m q)⁻¹ ^ 12)
      fun _ => integrable_inv_omegaMass_pow_twelve hm
  have hint_xy : Integrable (fun xy : (Fin n₁ → Momentum) × (Fin n₂ → Momentum) =>
      (∏ k : Fin n₁, ∏ μ : Fin 4, (1 + |xy.1 k μ|)⁻¹ ^ 2) *
      (∏ k : Fin n₂, ∏ μ : Fin 4, (1 + |xy.2 k μ|)⁻¹ ^ 2)) (volume.prod volume) :=
    (integrable_inv_one_add_config n₁).mul_prod (integrable_inv_one_add_config n₂)
  have hint_joint : Integrable (Function.uncurry fun (xy : (Fin n₁ → Momentum) × (Fin n₂ → Momentum))
      (p : Fin r → Fin 3 → ℝ) => star (Au xy.1 p) * Bv xy.2 p) ((volume.prod volume).prod μr) := by
    refine ((hint_xy.mul_prod hint_p).const_mul (Cu * Cv)).mono' hmeas_joint (ae_of_all _ fun ⟨⟨x, y⟩, p⟩ => ?_)
    dsimp only [Function.uncurry_def]
    rw [norm_mul, norm_star]
    calc ‖Au x p‖ * ‖Bv y p‖
        ≤ (Cu * (∏ k : Fin n₁, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) *
          (Cv * (∏ k : Fin n₂, ∏ μ : Fin 4, (1 + |y k μ|)⁻¹ ^ 2) * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) :=
          mul_le_mul (hCu x p) (hCv y p) (norm_nonneg _) (by positivity)
      _ = Cu * Cv * ((∏ k : Fin n₁, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) *
            (∏ k : Fin n₂, ∏ μ : Fin 4, (1 + |y k μ|)⁻¹ ^ 2) *
            ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 12) := by
          have hpow12 : (∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) * (∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) =
              ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 12 := by
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => by ring
          rw [← hpow12]; ring
  rw [MeasureTheory.integral_integral_swap hint_joint]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [MeasureTheory.integral_prod_mul (f := fun x => star (Au x p)) (g := fun y => Bv y p),
    Complex.star_def, integral_conj]
  rfl

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
