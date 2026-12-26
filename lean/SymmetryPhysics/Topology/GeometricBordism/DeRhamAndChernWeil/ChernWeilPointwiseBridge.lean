/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilPontryagin4D
import SymmetryPhysics.Topology.Cobordism.HitchinThorpeAndChernWeil4D

/-!
# Pointwise Bridge from Chern–Weil First Pontryagin 4-Form to `pontryagin1Density4D`

Connects the smooth Chern–Weil first Pontryagin 4-form `firstPontryaginForm` /
`firstPontryaginCurvatureForm` to the pointwise algebraic curvature density `pontryagin1Density4D`
in `HitchinThorpeAndChernWeil4D.lean`:

1. `altWedge_two_two_eq_eps4`: pointwise expansion of `α ∧ β` on a 4-frame via the Levi-Civita
   symbol `eps4`.
2. `firstPontryaginForm_apply_eq_eps4`: evaluates `firstPontryaginForm C` on any tangent 4-frame
   as `(1 / (32 π²)) ∑_{i,j,k,l,p,q} ε_{klpq} Ω_{ij}(e_k, e_l) Ω_{ij}(e_p, e_q)`.
3. `firstPontryaginCurvatureForm_apply_eq_pontryagin1Density4D`: when `R : AlgRiemann4D` agrees
   pointwise with the curvature components of `C : SmoothOrthogonalConnection 4 M` in the dual
   orthonormal frame `C.dualFrame α x`, evaluating `firstPontryaginCurvatureForm C` on that frame
   equals `pontryagin1Density4D R` with exact sign and `1 / (32 π²)` normalization.
4. `exists_connection_firstPontryaginForm_ne_zero`: non-flat smooth `𝔰𝔬(4)` connection witness on
   `ℝ⁴` with `firstPontryaginForm C 0 (stdBasis 4) = 1 / (2 π²) ≠ 0`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open SymmetryPhysics.Gauge.BPSTInstanton4D SymmetryPhysics.Topology.Curvature4D
open scoped Classical ContDiff BigOperators Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

section PointwiseBridge

private lemma diffForm_sum_eval' {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι' : Type*} {k : ℕ} (s : Finset ι') (f : ι' → DiffForm I M k)
    (x : M) (w : Fin k → E) : (∑ c ∈ s, f c) x w = ∑ c ∈ s, f c x w := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

private lemma extDeriv_neg_bridge {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} (η : DiffForm I M k) : extDeriv (-η) = -extDeriv η := by
  simpa using extDeriv_smul (-1 : ℝ) η

private lemma wedge_neg_left_bridge {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {p q : ℕ} (α : DiffForm I M p) (β : DiffForm I M q) :
    DiffForm.wedge (-α) β = -DiffForm.wedge α β := by
  simpa using DiffForm.wedge_smul_left (-1 : ℝ) α β

private lemma wedge_neg_right_bridge {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {p q : ℕ} (α : DiffForm I M p) (β : DiffForm I M q) :
    DiffForm.wedge α (-β) = -DiffForm.wedge α β := by
  simpa using DiffForm.wedge_smul_right (-1 : ℝ) α β

private lemma eps4Int_swap_pos (v : Fin 4 → Fin 4) {i j : Fin 4} (hij : i ≠ j) :
    eps4Int (v (Equiv.swap i j 0)) (v (Equiv.swap i j 1)) (v (Equiv.swap i j 2)) (v (Equiv.swap i j 3)) =
      -eps4Int (v 0) (v 1) (v 2) (v 3) := by
  have h01 : ∀ a b c d : Fin 4, eps4Int b a c d = -eps4Int a b c d := by decide
  have h02 : ∀ a b c d : Fin 4, eps4Int c b a d = -eps4Int a b c d := by decide
  have h03 : ∀ a b c d : Fin 4, eps4Int d b c a = -eps4Int a b c d := by decide
  have h12 : ∀ a b c d : Fin 4, eps4Int a c b d = -eps4Int a b c d := by decide
  have h13 : ∀ a b c d : Fin 4, eps4Int a d c b = -eps4Int a b c d := by decide
  have h23 : ∀ a b c d : Fin 4, eps4Int a b d c = -eps4Int a b c d := by decide
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | (
    simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.mk_zero, Fin.mk_one]
    first | exact h01 _ _ _ _ | exact h02 _ _ _ _ | exact h03 _ _ _ _ |
      exact h12 _ _ _ _ | exact h13 _ _ _ _ | exact h23 _ _ _ _)

private lemma eps4Int_perm_eq_sign (σ : Equiv.Perm (Fin 4)) :
    eps4Int (σ 0) (σ 1) (σ 2) (σ 3) = (Equiv.Perm.sign σ : ℤ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ a b hab ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one]
    simpa [Equiv.Perm.mul_apply, ih] using eps4Int_swap_pos (fun k ↦ σ k) hab

private lemma eps4Int_eq_zero_of_not_injective (k l p q : Fin 4)
    (h : ¬Function.Injective ![k, l, p, q]) : eps4Int k l p q = 0 := by
  have hdec : ∀ a b c d : Fin 4,
      (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) → eps4Int a b c d = 0 := by decide
  refine hdec k l p q ?_
  by_contra hne; push Not at hne
  rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩
  exact h fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all

private lemma sum_eps4_eq_sum_perm (f g : Fin 4 → Fin 4 → ℝ) :
    ∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, eps4 k l p q * f k l * g p q =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * f (σ 0) (σ 1) * g (σ 2) (σ 3) := by
  have hpart : ∀ k l p q : Fin 4, eps4 k l p q * f k l * g p q =
      ∑ σ : Equiv.Perm (Fin 4), if (σ 0, σ 1, σ 2, σ 3) = (k, l, p, q) then
        (Equiv.Perm.sign σ : ℝ) * f (σ 0) (σ 1) * g (σ 2) (σ 3) else 0 := fun k l p q ↦ by
    by_cases h : ∃ σ : Equiv.Perm (Fin 4), (σ 0, σ 1, σ 2, σ 3) = (k, l, p, q)
    · obtain ⟨σ₀, hσ₀⟩ := h
      rw [Finset.sum_eq_single σ₀]
      · simp only [hσ₀, ↓reduceIte]
        have hk : σ₀ 0 = k := by simpa using congrArg Prod.fst hσ₀
        have hl : σ₀ 1 = l := by simpa using congrArg (fun t ↦ t.2.1) hσ₀
        have hp : σ₀ 2 = p := by simpa using congrArg (fun t ↦ t.2.2.1) hσ₀
        have hq : σ₀ 3 = q := by simpa using congrArg (fun t ↦ t.2.2.2) hσ₀
        rw [← hk, ← hl, ← hp, ← hq, eps4, eps4Int_perm_eq_sign σ₀]
      · intro τ _ hne; rw [if_neg]; intro hτ; apply hne
        have heq := hτ.trans hσ₀.symm
        ext a; fin_cases a
        · exact congrArg Fin.val (congrArg Prod.fst heq)
        · exact congrArg Fin.val (congrArg (fun t ↦ t.2.1) heq)
        · exact congrArg Fin.val (congrArg (fun t ↦ t.2.2.1) heq)
        · exact congrArg Fin.val (congrArg (fun t ↦ t.2.2.2) heq)
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · push Not at h
      have heps0 := eps4Int_eq_zero_of_not_injective k l p q fun hinj ↦
        h (Equiv.ofBijective ![k, l, p, q] (Finite.injective_iff_bijective.mp hinj)) rfl
      simp [eps4, heps0, h]
  simp_rw [hpart]
  calc ∑ k, ∑ l, ∑ p, ∑ q, ∑ σ : Equiv.Perm (Fin 4),
        (if (σ 0, σ 1, σ 2, σ 3) = (k, l, p, q) then (Equiv.Perm.sign σ : ℝ) * f (σ 0) (σ 1) * g (σ 2) (σ 3) else 0)
      = ∑ t : Fin 4 × Fin 4 × Fin 4 × Fin 4, ∑ σ : Equiv.Perm (Fin 4),
          (if (σ 0, σ 1, σ 2, σ 3) = t then (Equiv.Perm.sign σ : ℝ) * f (σ 0) (σ 1) * g (σ 2) (σ 3) else 0) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ σ : Equiv.Perm (Fin 4), ∑ t : Fin 4 × Fin 4 × Fin 4 × Fin 4,
          (if (σ 0, σ 1, σ 2, σ 3) = t then (Equiv.Perm.sign σ : ℝ) * f (σ 0) (σ 1) * g (σ 2) (σ 3) else 0) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun σ _ ↦ by simp

/-- Pointwise evaluation of a wedge of two 2-forms on a 4-frame `e : Fin 4 → E` via `eps4`. -/
lemma altWedge_two_two_eq_eps4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : E [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → E) :
    altWedge α β e = (1 / 4 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
      eps4 k l p q * α ![e k, e l] * β ![e p, e q] := by
  have hfac := factorial_mul_altMapWedge_apply α.toAlternatingMap β.toAlternatingMap e
  rw [show (((Nat.factorial 2 * Nat.factorial 2 : ℕ) : ℝ)) = 4 by norm_num] at hfac
  have heq : (∑ σ : Equiv.Perm (Fin 2 ⊕ Fin 2), (Equiv.Perm.sign σ : ℤ) •
        (α.toAlternatingMap (fun i ↦ e (finSumFinEquiv (σ (Sum.inl i)))) *
         β.toAlternatingMap (fun j ↦ e (finSumFinEquiv (σ (Sum.inr j)))))) =
      ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) * α ![e (τ 0), e (τ 1)] * β ![e (τ 2), e (τ 3)] := by
    refine Fintype.sum_equiv (Equiv.permCongr finSumFinEquiv) _ _ fun σ ↦ ?_
    rw [Equiv.Perm.sign_permCongr, zsmul_eq_mul, mul_assoc]; congr 1
    congr 1
    · change α _ = α _; congr 1; ext i; fin_cases i <;> rfl
    · change β _ = β _; congr 1; ext j; fin_cases j <;> rfl
  rw [heq, ← sum_eps4_eq_sum_perm (fun k l ↦ α ![e k, e l]) (fun p q ↦ β ![e p, e q])] at hfac
  change altMapWedge α.toAlternatingMap β.toAlternatingMap e = _; linarith

/-- Pointwise evaluation of `firstPontryaginForm` on a 4-frame via the Levi-Civita symbol `eps4`. -/
theorem firstPontryaginForm_apply_eq_eps4 {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (C : SmoothOrthogonalBundleConnection I M 4) (α : C.atlas.ι) (x : C.atlas.U α)
    (e : Fin 4 → TangentSpace I x.1) :
    firstPontryaginForm C x.1 e =
      (1 / (32 * Real.pi ^ 2)) *
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          eps4 k l p q * (localCurvature C α i j x ![e k, e l]) * (localCurvature C α i j x ![e p, e q]) := by
  rw [firstPontryaginForm_apply C α x]
  let eE : Fin 4 → E := e
  change -(1 / (8 * Real.pi ^ 2)) *
    (∑ i : Fin 4, ∑ j : Fin 4, DiffForm.wedge (localCurvature C α i j) (localCurvature C α j i)) x eE = _
  rw [diffForm_sum_eval']
  have hterm : ∀ i j : Fin 4, DiffForm.wedge (localCurvature C α i j) (localCurvature C α j i) x eE =
      -(1 / 4 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        eps4 k l p q * (localCurvature C α i j x ![e k, e l]) * (localCurvature C α i j x ![e p, e q]) := fun i j ↦ by
    rw [localCurvature_skew C α i j, wedge_neg_right_bridge]
    let e' : Fin 4 → E := fun a ↦ (modelToTangent I x).symm (e a)
    let η : E [⋀^Fin 2]→L[ℝ] ℝ :=
      (localCurvature C α i j x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap
    have hw := altWedge_two_two_eq_eps4 η η e'
    have hfe : ∀ a b : Fin 4, η ![e' a, e' b] = localCurvature C α i j x ![e a, e b] := fun a b ↦ rfl
    simp_rw [hfe] at hw; change -(altWedge η η e') = _; rw [hw]; ring
  have hsum : (∑ i : Fin 4, (∑ j : Fin 4,
        DiffForm.wedge (localCurvature C α i j) (localCurvature C α j i)) x eE) =
      -(1 / 4 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        eps4 k l p q * (localCurvature C α i j x ![e k, e l]) * (localCurvature C α i j x ![e p, e q]) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffForm_sum_eval', Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum]; ring

/-- Pointwise match on a smooth 4-manifold: evaluating `firstPontryaginCurvatureForm C` on
`C.dualFrame α x` equals `pontryagin1Density4D R` for any `R : AlgRiemann4D` matching the curvature
components in that frame. -/
theorem firstPontryaginCurvatureForm_apply_eq_pontryagin1Density4D
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M]
    (C : SmoothOrthogonalConnection 4 M) (α : C.toBundleConnection.atlas.ι)
    (x : C.toBundleConnection.atlas.U α) (R : AlgRiemann4D)
    (hR : ∀ i j k l : Fin 4,
      R.val i j k l = localCurvature C.toBundleConnection α i j x ![C.dualFrame α x k, C.dualFrame α x l]) :
    firstPontryaginCurvatureForm C x.1 (C.dualFrame α x) = pontryagin1Density4D R := by
  rw [firstPontryaginCurvatureForm, firstPontryaginForm_apply_eq_eps4 C.toBundleConnection α x,
    pontryagin1Density4D]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hR i j k l, hR i j p q]

/-- Explicit non-flat smooth `𝔰𝔬(4)` connection on the trivial rank-4 bundle over `ℝ⁴`:
`A_{01} = -A_{10} = x₀ dx₁ + x₂ dx₃`, with `firstPontryaginForm C 0 (stdBasis 4) = 1 / (2 π²) ≠ 0`. -/
theorem exists_connection_firstPontryaginForm_ne_zero :
    ∃ C : SmoothOrthogonalBundleConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 4,
      firstPontryaginForm C 0 (stdBasis 4) = 1 / (2 * Real.pi ^ 2) ∧ firstPontryaginForm C ≠ 0 := by
  let B := trivialBundleAtlas (I := 𝓡 4) (M := EuclideanSpace ℝ (Fin 4)) 4
  let U0 : Opens (EuclideanSpace ℝ (Fin 4)) := B.U ()
  let x0 : U0 := ⟨0, trivial⟩
  let xFun (a : Fin 4) : C^∞⟮𝓡 4, ↥U0; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x ↦ x.1 a, (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp (contMDiff_opensVal U0)⟩
  let dx (a : Fin 4) : DiffForm (𝓡 4) ↥U0 1 := extDeriv (DiffForm.ofSmoothFun (xFun a))
  let a01 : DiffForm (𝓡 4) ↥U0 1 := DiffForm.smulFun (xFun 0) (dx 1) + DiffForm.smulFun (xFun 2) (dx 3)
  let A : MatDiffForm (𝓡 4) ↥U0 4 1 := fun i j ↦ if i = 0 ∧ j = 1 then a01 else if i = 1 ∧ j = 0 then -a01 else 0
  have hlaw : ∀ β α : Unit,
      matPullback (opensInterR (B.U α) (B.U β)) (contMDiff_opensInterR _ _) A =
      matSmulRight (matSmulLeft (B.g β α)
        (matPullback (opensInterL (B.U α) (B.U β)) (contMDiff_opensInterL _ _) A))
        (matTranspose (B.g β α)) - matSmulRight (matDeriv (B.g β α)) (matTranspose (B.g β α)) := fun _ _ ↦ by
    have hdg : matDeriv (B.g () ()) = 0 := Matrix.ext fun i j ↦ extDeriv_ofSmoothFun_const _
    rw [hdg]; refine Matrix.ext fun i j ↦ ?_; ext x v; let w : Fin 1 → EuclideanSpace ℝ (Fin 4) := v
    have hL : (pullbackForm (opensInterR (B.U ()) (B.U ())) (contMDiff_opensInterR _ _) (A i j)) x w =
        A i j ⟨x.1, trivial⟩ w :=
      congrArg (fun φ : (EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ w)
        (pullbackForm_opensInterR_eq _ (A i j) x)
    have hR1 : (matSmulRight (matSmulLeft (B.g () ())
        (matPullback (opensInterL (B.U ()) (B.U ())) (contMDiff_opensInterL _ _) A))
        (matTranspose (B.g () ())) i j) x w = A i j ⟨x.1, trivial⟩ w := by
      change (∑ l : Fin 4, DiffForm.smulFun (B.g () () j l) (∑ m : Fin 4, DiffForm.smulFun (B.g () () i m)
        (pullbackForm (opensInterL (B.U ()) (B.U ())) (contMDiff_opensInterL _ _) (A m l)))) x w = _
      rw [diffForm_sum_eval']
      have hterm : ∀ l : Fin 4, (DiffForm.smulFun (B.g () () j l) (∑ m : Fin 4, DiffForm.smulFun (B.g () () i m)
          (pullbackForm (opensInterL (B.U ()) (B.U ())) (contMDiff_opensInterL _ _) (A m l)))) x w =
          (if j = l then (1 : ℝ) else 0) * A i l ⟨x.1, trivial⟩ w := fun l ↦ by
        change (if j = l then (1 : ℝ) else 0) * (∑ m : Fin 4, DiffForm.smulFun (B.g () () i m)
          (pullbackForm (opensInterL (B.U ()) (B.U ())) (contMDiff_opensInterL _ _) (A m l))) x w = _
        congr 1; rw [diffForm_sum_eval']
        have hm : ∀ m : Fin 4, (DiffForm.smulFun (B.g () () i m)
            (pullbackForm (opensInterL (B.U ()) (B.U ())) (contMDiff_opensInterL _ _) (A m l))) x w =
            (if i = m then (1 : ℝ) else 0) * A m l ⟨x.1, trivial⟩ w := fun m ↦
          congrArg ((if i = m then (1 : ℝ) else 0) * ·)
            (congrArg (fun φ : (EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ w)
              (pullbackForm_opensInterL_eq _ (A m l) x))
        rw [Finset.sum_congr rfl fun m _ ↦ hm m]; simp
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l]; simp
    have hR2 : (matSmulRight (0 : MatDiffForm (𝓡 4) ↥(B.U () ⊓ B.U ()) 4 1)
        (matTranspose (B.g () ())) i j) x w = 0 := by
      change (∑ l : Fin 4, DiffForm.smulFun (B.g () () j l) (0 : DiffForm (𝓡 4) _ 1)) x w = 0
      rw [diffForm_sum_eval']; exact Finset.sum_eq_zero fun _ _ ↦ by change _ * (0 : ℝ) = 0; ring
    change (pullbackForm (opensInterR (B.U ()) (B.U ())) (contMDiff_opensInterR _ _) (A i j)) x w =
      (matSmulRight (matSmulLeft (B.g () ()) _) (matTranspose (B.g () ())) i j) x w -
      (matSmulRight 0 (matTranspose (B.g () ())) i j) x w
    rw [hL, hR1, hR2, sub_zero]
  let C : SmoothOrthogonalBundleConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 4 :=
    ⟨B, fun _ ↦ A, fun _ i j ↦ by
      dsimp only [A]
      by_cases h1 : i = 0 ∧ j = 1
      · rcases h1 with ⟨rfl, rfl⟩; simp; rfl
      · by_cases h2 : i = 1 ∧ j = 0
        · rcases h2 with ⟨rfl, rfl⟩; simp; exact (neg_neg _).symm
        · have h3 : ¬(j = 0 ∧ i = 1) := fun ⟨hj, hi⟩ ↦ h2 ⟨hi, hj⟩
          have h4 : ¬(j = 1 ∧ i = 0) := fun ⟨hj, hi⟩ ↦ h1 ⟨hi, hj⟩
          simp [h1, h2, h3, h4]; exact neg_zero.symm, hlaw⟩
  have hdx : ∀ (a : Fin 4) (y : U0) (v : EuclideanSpace ℝ (Fin 4)), dx a y (fun _ ↦ v) = v a := fun a y v ↦ by
    have hpb : dx a = pullbackForm (Subtype.val : U0 → EuclideanSpace ℝ (Fin 4))
        (contMDiff_opensVal U0) (coordOneForm a) := by
      have h1 : DiffForm.ofSmoothFun (xFun a) = pullbackForm (Subtype.val : U0 → EuclideanSpace ℝ (Fin 4))
          (contMDiff_opensVal U0)
          (DiffForm.ofSmoothFun ⟨fun z ↦ z a, (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff⟩) := by
        ext z u; rfl
      rw [show dx a = extDeriv (DiffForm.ofSmoothFun (xFun a)) from rfl, h1, ← pullbackForm_extDeriv]
      congr 1; ext z u; let uE : Fin (0 + 1) → EuclideanSpace ℝ (Fin 4) := u
      have hc : formInChart (𝓡 4)
          (DiffForm.ofSmoothFun ⟨fun z ↦ z a, (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff⟩)
          (chartAt _ z) = fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (w a) := by ext w _; rfl
      change (ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ
          (formInChart (𝓡 4) _ (chartAt _ z)) (Set.range (𝓡 4)) (extChartAt (𝓡 4) z z))) uE = (uE 0) a
      rw [hc, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
      have hlin : (fun w : EuclideanSpace ℝ (Fin 4) ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 0) (w a)) =
          fun w ↦ (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) a)
            (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 0) (1 : ℝ))) w := by
        ext w _; simp
      rw [hlin, (ContinuousLinearMap.hasFDerivAt _).fderiv,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply]; simp
    rw [hpb, pullbackForm_opensVal_eq]; rfl
  have hAA : matWedge A A = 0 := Matrix.ext fun i j ↦ by
    have h00 : DiffForm.wedge a01 a01 = 0 := by
      have hc := DiffForm.wedge_comm a01 a01
      rw [show (-1 : ℝ) ^ (1 * 1) = -1 by norm_num, neg_one_smul, DiffForm.castDegree_rfl] at hc
      ext y v; have hv := congrArg (fun η : DiffForm (𝓡 4) ↥U0 2 ↦ η y v) hc
      rw [DiffForm.neg_apply, ContinuousAlternatingMap.neg_apply] at hv
      change DiffForm.wedge a01 a01 y v = 0; linarith
    fin_cases i <;> fin_cases j <;> simp [matWedge, A, Fin.sum_univ_four,
      DiffForm.wedge_zero_left, DiffForm.wedge_zero_right, wedge_neg_left_bridge, wedge_neg_right_bridge, h00]
  have hda01 : extDeriv a01 = DiffForm.wedge (dx 0) (dx 1) + DiffForm.wedge (dx 2) (dx 3) := by
    have hsz : ∀ (f : C^∞⟮𝓡 4, ↥U0; 𝓘(ℝ), ℝ⟯), DiffForm.smulFun f (0 : DiffForm (𝓡 4) ↥U0 2) = 0 :=
      fun f ↦ by ext y v; simp
    simp only [a01, extDeriv_add, extDeriv_smulFun, dx, extDeriv_extDeriv, hsz, add_zero,
      DiffForm.castDegree_rfl]
  have hwdx : ∀ (a b k l : Fin 4), DiffForm.wedge (dx a) (dx b) x0 ![stdBasis 4 k, stdBasis 4 l] =
      (if k = a ∧ l = b then (1 : ℝ) else 0) - (if k = b ∧ l = a then 1 else 0) := fun a b k l ↦ by
    let α' : (EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
      ((dx a x0).compContinuousLinearMap (modelToTangent (𝓡 4) x0).toContinuousLinearMap).toAlternatingMap
    let β' : (EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
      ((dx b x0).compContinuousLinearMap (modelToTangent (𝓡 4) x0).toContinuousLinearMap).toAlternatingMap
    let v2 : Fin (1 + 1) → EuclideanSpace ℝ (Fin 4) := ![stdBasis 4 k, stdBasis 4 l]
    have hfac := factorial_mul_altMapWedge_apply α' β' v2
    rw [show (((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℝ)) = 1 by norm_num, one_mul] at hfac
    change altMapWedge α' β' v2 = _
    rw [hfac, Fintype.sum_equiv (Equiv.permCongr finSumFinEquiv) _
      (fun τ : Equiv.Perm (Fin 2) ↦ (Equiv.Perm.sign τ : ℝ) * (v2 (τ 0) a * v2 (τ 1) b)) (fun σ ↦ by
      rw [Equiv.Perm.sign_permCongr, zsmul_eq_mul]; congr 1; congr 1
      · have h0 : (fun i : Fin 1 ↦ v2 (finSumFinEquiv (σ (Sum.inl i)))) =
            fun _ ↦ v2 ((Equiv.permCongr finSumFinEquiv σ) 0) :=
          funext fun i ↦ by rw [Fin.eq_zero i]; rfl
        change dx a x0 (fun i ↦ v2 (finSumFinEquiv (σ (Sum.inl i)))) = _; rw [h0]; exact hdx a x0 _
      · have h1 : (fun j : Fin 1 ↦ v2 (finSumFinEquiv (σ (Sum.inr j)))) =
            fun _ ↦ v2 ((Equiv.permCongr finSumFinEquiv σ) 1) :=
          funext fun j ↦ by rw [Fin.eq_zero j]; rfl
        change dx b x0 (fun j ↦ v2 (finSumFinEquiv (σ (Sum.inr j)))) = _; rw [h1]; exact hdx b x0 _)]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [v2, stdBasis_apply, PiLp.single_apply, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
      Equiv.Perm.sign_one, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases h1 : a = k <;> by_cases h2 : b = l <;> by_cases h3 : a = l <;> by_cases h4 : b = k
    all_goals
      simp only [h1, h2, h3, h4, eq_comm (a := k) (b := a), eq_comm (a := l) (b := b),
        eq_comm (a := k) (b := b), eq_comm (a := l) (b := a), and_self, and_false, false_and, ↓reduceIte]
      by_cases h5 : k = l <;> (try simp only [h5, eq_comm (a := l) (b := k), and_self, ↓reduceIte]) <;> ring
  have hval_eq : firstPontryaginForm C 0 (stdBasis 4) = 1 / (2 * Real.pi ^ 2) := by
    rw [firstPontryaginForm_apply C () x0]
    have hC : localCurvature C () = matExtDeriv A := by simp [localCurvature, matCurvature, C, hAA]
    change -(1 / (8 * Real.pi ^ 2)) *
      (∑ i : Fin 4, ∑ j : Fin 4, DiffForm.wedge (localCurvature C () i j) (localCurvature C () j i))
        x0 (stdBasis 4) = _
    rw [hC, diffForm_sum_eval']
    have htr : (∑ i : Fin 4, (∑ j : Fin 4, DiffForm.wedge (matExtDeriv A i j) (matExtDeriv A j i))
        x0 (stdBasis 4)) = -2 * DiffForm.wedge (extDeriv a01) (extDeriv a01) x0 (stdBasis 4) := by
      simp_rw [diffForm_sum_eval']
      have hterm : ∀ i j : Fin 4, DiffForm.wedge (matExtDeriv A i j) (matExtDeriv A j i) x0 (stdBasis 4) =
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
            -(DiffForm.wedge (extDeriv a01) (extDeriv a01) x0 (stdBasis 4)) else 0 := fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          (simp [matExtDeriv, A, extDeriv_zero, extDeriv_neg_bridge, DiffForm.wedge_zero_right,
            wedge_neg_left_bridge, wedge_neg_right_bridge]; try rfl)
      simp_rw [hterm, Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_false, or_true,
        or_self, ↓reduceIte]; ring
    rw [htr]
    have hsq : DiffForm.wedge (extDeriv a01) (extDeriv a01) x0 (stdBasis 4) = 2 := by
      let η0 : (EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ :=
        (extDeriv a01 x0).compContinuousLinearMap (modelToTangent (𝓡 4) x0).toContinuousLinearMap
      have hw := altWedge_two_two_eq_eps4 η0 η0 (stdBasis 4)
      have heval : ∀ k l : Fin 4, η0 ![stdBasis 4 k, stdBasis 4 l] =
          ((if k = 0 ∧ l = 1 then (1 : ℝ) else 0) - (if k = 1 ∧ l = 0 then 1 else 0)) +
          ((if k = 2 ∧ l = 3 then 1 else 0) - (if k = 3 ∧ l = 2 then 1 else 0)) := fun k l ↦ by
        change extDeriv a01 x0 ![stdBasis 4 k, stdBasis 4 l] = _
        rw [hda01, DiffForm.add_apply, ContinuousAlternatingMap.add_apply, hwdx, hwdx]
      change altWedge η0 η0 (stdBasis 4) = 2
      rw [hw]; simp_rw [heval]
      have hrow : ∀ k l : Fin 4,
          ∑ p : Fin 4, ∑ q : Fin 4, eps4 k l p q *
            (((if p = 0 ∧ q = 1 then (1 : ℝ) else 0) - (if p = 1 ∧ q = 0 then 1 else 0)) +
             ((if p = 2 ∧ q = 3 then 1 else 0) - (if p = 3 ∧ q = 2 then 1 else 0))) =
          eps4 k l 0 1 - eps4 k l 1 0 + eps4 k l 2 3 - eps4 k l 3 2 := fun k l ↦ by
        simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]; ring
      have hfac : ∀ (F : Fin 4 → Fin 4 → ℝ),
          (∑ k : Fin 4, ∑ l : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, eps4 k l p q * F k l * F p q) =
          ∑ k : Fin 4, ∑ l : Fin 4, F k l * ∑ p : Fin 4, ∑ q : Fin 4, eps4 k l p q * F p q :=
        fun F ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hfac]; simp_rw [hrow, Fin.sum_univ_four, eps4]
      have he : eps4Int 0 1 2 3 = 1 ∧ eps4Int 0 1 3 2 = -1 ∧ eps4Int 1 0 2 3 = -1 ∧ eps4Int 1 0 3 2 = 1 ∧
          eps4Int 2 3 0 1 = 1 ∧ eps4Int 2 3 1 0 = -1 ∧ eps4Int 3 2 0 1 = -1 ∧ eps4Int 3 2 1 0 = 1 ∧
          eps4Int 0 1 0 1 = 0 ∧ eps4Int 0 1 1 0 = 0 ∧ eps4Int 1 0 0 1 = 0 ∧ eps4Int 1 0 1 0 = 0 ∧
          eps4Int 2 3 2 3 = 0 ∧ eps4Int 2 3 3 2 = 0 ∧ eps4Int 3 2 2 3 = 0 ∧ eps4Int 3 2 3 2 = 0 := by decide
      rcases he with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
      norm_num
    rw [hsq]; field_simp [Real.pi_ne_zero]; ring
  exact ⟨C, hval_eq, fun h0 ↦ by
    have hv := congrArg (fun η : DiffForm (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 4 ↦ η 0 (stdBasis 4)) h0
    have hpos : (1 : ℝ) / (2 * Real.pi ^ 2) > 0 := by positivity
    linarith [show firstPontryaginForm C 0 (stdBasis 4) = 0 from hv]⟩

end PointwiseBridge

end SymmetryPhysics.Topology.GeometricBordism
