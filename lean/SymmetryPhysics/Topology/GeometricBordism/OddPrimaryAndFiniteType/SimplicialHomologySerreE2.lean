/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialHomologySerreD1
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SerreE2EdgeMaps

/-!
# `E^2` Identification, FG Transfer, and Product Homology Finiteness

Upgrades any relative-homology trivialization satisfying the alternating face-sign law into an
`E^2` identification and Noetherian finite-generation transfer theorems:

1. **Unified `E^2` identification (`serreIntE2_equiv_of_triv`):**
   `(serreIntChainComplex p).E 2 r q ≃ₗ[ℤ] ((intNormComplex B).tensor (IntHomology F q)).Homology r`.
2. **Noetherian FG transfer (`fg_total_of_triv`, `fg_base_of_triv`,
   `intHomology_zero_equiv_int_of_connected`):** transfers finite generation of integral homology
   in both directions (`B, F → E` and `E, F → B` when `F` is path-connected).
3. **Product FG homology (`prod_intHomology_fg`):** for arbitrary simplicial sets `B, F : SSet.{0}`,
   finitely generated `H_p(B; ℤ)` and `H_q(F; ℤ)` (`p, q ≤ d`) imply finitely generated `H_n(B ⊗ F; ℤ)`
   (`n ≤ d`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

/-! ### 1. Unified `E^2` Identification -/

private def dfinsuppEquivFinsupp {ι : Type} {A : ι → Type} {M : Type}
    [∀ i, AddCommGroup (A i)] [AddCommGroup M] (e : ∀ i, A i ≃+ M) :
    DFinsupp A ≃+ (ι →₀ M) :=
  let toF : DFinsupp A →+ (ι →₀ M) :=
    DFinsupp.liftAddHom fun i => (Finsupp.singleAddHom i).comp (e i).toAddMonoidHom
  let invF : (ι →₀ M) →+ DFinsupp A :=
    Finsupp.liftAddHom fun i => (DFinsupp.singleAddHom (β := A) i).comp (e i).symm.toAddMonoidHom
  have hL : invF.comp toF = AddMonoidHom.id _ :=
    DFinsupp.addHom_ext' fun i => AddMonoidHom.ext fun a => by simp [toF, invF]
  have hR : toF.comp invF = AddMonoidHom.id _ :=
    Finsupp.addHom_ext' fun i => AddMonoidHom.ext fun m => by simp [toF, invF]
  { toFun := toF
    invFun := invF
    left_inv := DFunLike.congr_fun hL
    right_inv := DFunLike.congr_fun hR
    map_add' := toF.map_add }

private lemma dfinsuppEquivFinsupp_apply {ι : Type} {A : ι → Type} {M : Type}
    [∀ i, AddCommGroup (A i)] [AddCommGroup M] (e : ∀ i, A i ≃+ M) (x : DFinsupp A) (i : ι) :
    dfinsuppEquivFinsupp e x i = e i (x i) := by
  induction x using DFinsupp.induction with
  | h0 => rw [map_zero, Finsupp.zero_apply, DFinsupp.zero_apply, map_zero]
  | ha j a f _ _ ih =>
    rw [map_add, Finsupp.add_apply, DFinsupp.add_apply, map_add, ih]; congr 1
    change (DFinsupp.liftAddHom fun k => (Finsupp.singleAddHom k).comp (e k).toAddMonoidHom) (DFinsupp.single j a) i = _
    rw [DFinsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      Finsupp.singleAddHom_apply, Finsupp.single_apply, DFinsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · exact (map_zero _).symm

private lemma finsuppTensorEquiv_single_tmul {α M : Type} [AddCommGroup M] (a : α) (c : ℤ) (m : M) :
    finsuppTensorEquiv α M (@TensorProduct.tmul ℤ _ _ _ _ _ _ (AddCommGroup.toIntModule M) (Finsupp.single a c) m) =
      Finsupp.single a (c • m) := by
  dsimp only [finsuppTensorEquiv]
  change TensorProduct.lift _ (@TensorProduct.tmul ℤ _ _ _ _ _ _ (AddCommGroup.toIntModule M) (Finsupp.single a c) m) =
    Finsupp.single a (c • m)
  rw [TensorProduct.lift.tmul]; simp

private lemma finsuppTensorEquiv_symm_single {α M : Type} [AddCommGroup M] (a : α) (m : M) :
    (finsuppTensorEquiv α M).symm (Finsupp.single a m) =
      @TensorProduct.tmul ℤ _ _ _ _ _ _ (AddCommGroup.toIntModule M) (Finsupp.single a (1 : ℤ)) m := by
  apply (finsuppTensorEquiv α M).injective
  rw [LinearEquiv.apply_symm_apply, finsuppTensorEquiv_single_tmul, one_zsmul]

/-- Unified `E^2` identification from any relative homology trivialization obeying the face-sign law. -/
def serreIntE2_equiv_of_triv {E B F : SSet.{0}} (p : E ⟶ B) (q : ℕ)
    (triv : ∀ {r : ℕ} (b : B _⦋r⦌),
      IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (q + r) ≃ₗ[ℤ] IntHomology F q)
    (htriv_congr : ∀ {r : ℕ} {b₁ b₂ : B _⦋r⦌} (h : b₁ = b₂) (x),
      triv b₂ (intRelHomologyCongr p h (q + r) x) = triv b₁ x)
    (htriv_face : ∀ {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2))
      (x : IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (q + (r + 1))),
      triv (B.δ i b) (facePullbackRelProj p b i (q + r) x) = ((-1 : ℤ) ^ (i : ℕ)) • triv b x)
    (r : ℕ) :
    (serreIntChainComplex p).E 2 r q ≃ₗ[ℤ] ((intNormComplex B).tensor (IntHomology F q)).Homology r := by
  let e1 (k : ℕ) : (serreIntChainComplex p).E 1 k q ≃ₗ[ℤ] ((intNormComplex B).tensor (IntHomology F q)).C k :=
    ((((serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm k q)).toAddEquiv.trans
      (serreIntE1Equiv p k (q + k)).toAddEquiv).trans
      ((dfinsuppEquivFinsupp fun b : B.nonDegenerate k => (triv b.1).toAddEquiv).trans
        (finsuppTensorEquiv (B.nonDegenerate k) (IntHomology F q)).symm.toAddEquiv)).toIntLinearEquiv
  refine e2_equiv_homology_of_e1_iso (serreIntChainComplex p) ((intNormComplex B).tensor (IntHomology F q)) q e1 (fun k => ?_) r
  have hgen : ∀ (b : B.nonDegenerate (k + 1))
      (x : IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) (q + (k + 1))),
      let y := ((serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm (k + 1) q)).symm
        ((serreIntE1Equiv p (k + 1) (q + (k + 1))).symm (DFinsupp.single b x))
      e1 k ((serreIntChainComplex p).pageCast 1 (by omega : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ))
          (by omega : (k + 1) + q - 1 = k + q)
          ((serreIntChainComplex p).diff 1 ((k + 1 : ℕ) : ℤ) ((k + 1) + q) y)) =
        ((intNormComplex B).tensor (IntHomology F q)).d k (e1 (k + 1) y) := fun b x => by
    intro y
    apply (finsuppTensorEquiv (B.nonDegenerate k) (IntHomology F q)).injective
    ext c
    have hL_cast : (serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm k q)
        ((serreIntChainComplex p).pageCast 1 (by omega : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ))
          (by omega : (k + 1) + q - 1 = k + q)
          ((serreIntChainComplex p).diff 1 ((k + 1 : ℕ) : ℤ) ((k + 1) + q) y)) =
        (serreIntChainComplex p).pageCast 1 (by omega : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ)) rfl
          ((serreIntChainComplex p).diff 1 ((k : ℤ) + 1) (q + k + 1)
            ((serreIntE1Equiv p (k + 1) (q + k + 1)).symm (DFinsupp.single b x))) := by
      have hdiff : ∀ {p₁ p₂ : ℤ} {n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) (hp' : p₁ - (1 : ℕ) = p₂ - (1 : ℕ))
          (hn' : n₁ - 1 = n₂ - 1) (z : (serreIntChainComplex p).Page 1 p₁ n₁),
          (serreIntChainComplex p).pageCast 1 hp' hn' ((serreIntChainComplex p).diff 1 p₁ n₁ z) =
            (serreIntChainComplex p).diff 1 p₂ n₂ ((serreIntChainComplex p).pageCast 1 hp hn z) := by
        intro _ _ _ _ hp hn _ _ _; subst hp; subst hn; rfl
      have hct : ∀ {p₁ p₂ p₃ : ℤ} {n₁ n₂ n₃ : ℕ} (hp₁ : p₁ = p₂) (hp₂ : p₂ = p₃)
          (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃) (z : (serreIntChainComplex p).Page 1 p₁ n₁),
          (serreIntChainComplex p).pageCast 1 hp₂ hn₂ ((serreIntChainComplex p).pageCast 1 hp₁ hn₁ z) =
            (serreIntChainComplex p).pageCast 1 (hp₁.trans hp₂) (hn₁.trans hn₂) z := by
        intro _ _ _ _ _ _ hp₁ hp₂ hn₁ hn₂ _; subst hp₁; subst hp₂; subst hn₁; subst hn₂; rfl
      have hcast_y : (serreIntChainComplex p).pageCast 1 (by omega : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1)
          (Nat.add_comm (k + 1) q) y = (serreIntE1Equiv p (k + 1) (q + k + 1)).symm (DFinsupp.single b x) := by
        dsimp only [y]
        have h1 : ∀ {p₁ p₂ : ℤ} {n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂)
            (u : (serreIntChainComplex p).Page 1 p₁ n₂),
            (serreIntChainComplex p).pageCast 1 hp hn (((serreIntChainComplex p).pageCast 1 rfl hn).symm u) =
              (serreIntChainComplex p).pageCast 1 hp rfl u := by
          intro _ _ _ _ hp hn _; subst hp; subst hn; rfl
        rw [h1]; exact (by
          have hp : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
          generalize (serreIntE1Equiv p (k + 1) (q + (k + 1))).symm (DFinsupp.single b x) = v
          cases hp; rfl)
      rw [hct, ← hcast_y, ← hdiff (by omega : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1)
        (by omega : (k + 1) + q = q + k + 1) (by omega) (by omega), hct]
    have hL : (finsuppTensorEquiv (B.nonDegenerate k) (IntHomology F q))
        (e1 k ((serreIntChainComplex p).pageCast 1 (by omega : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ))
          (by omega : (k + 1) + q - 1 = k + q)
          ((serreIntChainComplex p).diff 1 ((k + 1 : ℕ) : ℤ) ((k + 1) + q) y))) c =
        ∑ i : Fin (k + 2), if B.δ i b.1 = c.1 then ((-1 : ℤ) ^ (i : ℕ)) • triv b.1 x else 0 := by
      have he1_app : (finsuppTensorEquiv (B.nonDegenerate k) (IntHomology F q))
          (e1 k ((serreIntChainComplex p).pageCast 1 (by omega : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ))
            (by omega : (k + 1) + q - 1 = k + q)
            ((serreIntChainComplex p).diff 1 ((k + 1 : ℕ) : ℤ) ((k + 1) + q) y))) =
          dfinsuppEquivFinsupp (fun d : B.nonDegenerate k => (triv d.1).toAddEquiv)
            (serreIntE1Equiv p k (q + k)
              ((serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm k q)
                ((serreIntChainComplex p).pageCast 1 (by omega : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ))
                  (by omega : (k + 1) + q - 1 = k + q)
                  ((serreIntChainComplex p).diff 1 ((k + 1 : ℕ) : ℤ) ((k + 1) + q) y)))) :=
        LinearEquiv.apply_symm_apply _ _
      rw [he1_app, dfinsuppEquivFinsupp_apply, hL_cast]
      change triv c.1 (serreIntE1Equiv p k (q + k) _ c) = _
      rw [serreIntE1Equiv_d1 p k (q + k) b x c, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [htriv_congr h, htriv_face b.1 i x]
      · exact map_zero _
    have hy : e1 (k + 1) y = (finsuppTensorEquiv (B.nonDegenerate (k + 1)) (IntHomology F q)).symm
        (Finsupp.single b (triv b.1 x)) := by
      apply (finsuppTensorEquiv (B.nonDegenerate (k + 1)) (IntHomology F q)).injective
      rw [LinearEquiv.apply_symm_apply]
      have he1y : (finsuppTensorEquiv (B.nonDegenerate (k + 1)) (IntHomology F q)) (e1 (k + 1) y) =
          dfinsuppEquivFinsupp (fun d : B.nonDegenerate (k + 1) => (triv d.1).toAddEquiv) (DFinsupp.single b x) := by
        change (finsuppTensorEquiv _ _) ((finsuppTensorEquiv _ _).symm _) = _
        rw [LinearEquiv.apply_symm_apply]
        refine congrArg (dfinsuppEquivFinsupp fun d : B.nonDegenerate (k + 1) => (triv d.1).toAddEquiv) ?_
        change serreIntE1Equiv p (k + 1) (q + (k + 1))
          ((serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm (k + 1) q)
            (((serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm (k + 1) q)).symm
              ((serreIntE1Equiv p (k + 1) (q + (k + 1))).symm (DFinsupp.single b x)))) = _
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [he1y]; ext c'; rw [dfinsuppEquivFinsupp_apply, DFinsupp.single_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · exact map_zero _
    have hR : (finsuppTensorEquiv (B.nonDegenerate k) (IntHomology F q))
        (((intNormComplex B).tensor (IntHomology F q)).d k (e1 (k + 1) y)) c =
        ∑ i : Fin (k + 2), if B.δ i b.1 = c.1 then ((-1 : ℤ) ^ (i : ℕ)) • triv b.1 x else 0 := by
      rw [hy, finsuppTensorEquiv_symm_single]
      change (finsuppTensorEquiv (B.nonDegenerate k) (IntHomology F q))
        (@TensorProduct.tmul ℤ _ _ _ _ _ _ (AddCommGroup.toIntModule _)
          (intNormBoundary B k (Finsupp.single b 1)) (triv b.1 x)) c = _
      rw [intNormBoundary_single, TensorProduct.sum_tmul, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hnd heq heq
      · have hceq : (⟨B.δ i b.1, hnd⟩ : B.nonDegenerate k) = c := Subtype.ext heq
        rw [finsuppTensorEquiv_single_tmul, mul_one, hceq, Finsupp.single_eq_same]
      · have hne : (⟨B.δ i b.1, hnd⟩ : B.nonDegenerate k) ≠ c := fun h => heq (congrArg Subtype.val h)
        rw [finsuppTensorEquiv_single_tmul, Finsupp.single_eq_of_ne' hne]
      · exact (hnd (heq ▸ c.2)).elim
      · rw [TensorProduct.zero_tmul, map_zero, Finsupp.zero_apply]
    exact hL.trans hR.symm
  refine LinearMap.ext fun w => ?_
  have hw : w = ((serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm (k + 1) q)).symm
      ((serreIntE1Equiv p (k + 1) (q + (k + 1))).symm
        (serreIntE1Equiv p (k + 1) (q + (k + 1)) ((serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm (k + 1) q) w))) := by
    simp
  rw [hw]
  generalize serreIntE1Equiv p (k + 1) (q + (k + 1)) ((serreIntChainComplex p).pageCast 1 rfl (Nat.add_comm (k + 1) q) w) = u
  induction u using DFinsupp.induction with
  | h0 => simp
  | ha b x f _ _ ih =>
    simp only [map_add, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at ih ⊢
    rw [ih]; congr 1; exact hgen b x

/-! ### 2. FG Transfer and Path-Connected `H_0` -/

lemma fg_total_of_triv {E B F : SSet.{0}} (p : E ⟶ B) (d : ℕ)
    (htriv : ∀ q ≤ d, ∃ (triv : ∀ {r : ℕ} (b : B _⦋r⦌),
      IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (q + r) ≃ₗ[ℤ] IntHomology F q),
      (∀ {r : ℕ} {b₁ b₂ : B _⦋r⦌} (h : b₁ = b₂) (x), triv b₂ (intRelHomologyCongr p h (q + r) x) = triv b₁ x) ∧
      (∀ {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) (x),
        triv (B.δ i b) (facePullbackRelProj p b i (q + r) x) = ((-1 : ℤ) ^ (i : ℕ)) • triv b x))
    (hB : ∀ r ≤ d, Module.Finite ℤ (IntHomology B r))
    (hF : ∀ q ≤ d, Module.Finite ℤ (IntHomology F q)) :
    ∀ n ≤ d, Module.Finite ℤ (IntHomology E n) := fun n hn => by
  have hE2 : ∀ r ≤ n, Module.Finite ℤ ((serreIntChainComplex p).E 2 r (n - r)) := fun r hr => by
    obtain ⟨triv, hc, hf⟩ := htriv (n - r) (by omega)
    have hBr : Module.Finite ℤ ((intNormComplex B).Homology r) := by
      have := hB r (by omega); exact Module.Finite.equiv (intNormHomologyEquiv B r).symm
    have hBr1 : ∀ k, r = k + 1 → Module.Finite ℤ ((intNormComplex B).Homology k) := fun k hk => by
      have := hB k (by omega); exact Module.Finite.equiv (intNormHomologyEquiv B k).symm
    have hFq : Module.Finite ℤ (IntHomology F (n - r)) := hF (n - r) (by omega)
    have hFq' : @Module.Finite ℤ (IntHomology F (n - r)) _ _ (AddCommGroup.toIntModule _) :=
      @Module.Finite.equiv ℤ (IntHomology F (n - r)) (IntHomology F (n - r)) _ _ _ _ (AddCommGroup.toIntModule _)
        hFq ((AddEquiv.refl (IntHomology F (n - r))).toIntLinearEquiv)
    have hT := @IntChainComplex.fg_homology_tensor_of_fg (intNormComplex B) (fun _ => inferInstance)
      (IntHomology F (n - r)) _ hFq' r hBr hBr1
    exact Module.Finite.equiv (serreIntE2_equiv_of_triv p (n - r) triv hc hf r).symm
  have hTot := (serreIntChainComplex p).fg_total_of_fg_E2 n hE2
  exact Module.Finite.equiv (serreIntChainComplex_homologyEquiv p n)

/-- On any path-connected Kan complex `F`, `IntHomology F 0 ≃ₗ[ℤ] ℤ`. -/
def intHomology_zero_equiv_int_of_connected {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌)
    (h0 : Subsingleton (kanPi F f₀ 0)) : IntHomology F 0 ≃ₗ[ℤ] ℤ := by
  let aug : IntChain F 0 →ₗ[ℤ] ℤ := Finsupp.lsum ℤ fun _ => LinearMap.id
  have haug_bd : ∀ c : IntChain F 1, aug (intBoundary F 0 c) = 0 := fun c =>
    Finsupp.induction_linear c (by simp) (fun _ _ hx hy => by rw [map_add, map_add, hx, hy, add_zero]) fun e a => by
      rw [intBoundary_single, map_sum, Fin.sum_univ_two]
      simp [aug, Finsupp.lsum_single, Finsupp.single_neg, map_neg]
  let toInt : IntHomology F 0 →ₗ[ℤ] ℤ :=
    Submodule.liftQ (intBoundaries F 0) (aug.comp (intCycles F 0).subtype)
      (by rintro _ ⟨w, rfl⟩; exact haug_bd w)
  let fromInt : ℤ →ₗ[ℤ] IntHomology F 0 :=
    LinearMap.toSpanSingleton ℤ (IntHomology F 0) (intHomologyMk F 0 ⟨Finsupp.single f₀ 1, trivial⟩)
  refine LinearEquiv.ofLinearMap toInt fromInt ?_ ?_
  · refine LinearMap.ext_ring ?_
    change toInt (fromInt 1) = 1
    dsimp only [fromInt]; rw [LinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul, one_mul]
    change aug (Finsupp.single f₀ 1) = 1; simp [aug]
  · refine LinearMap.ext fun x => Quotient.inductionOn' x fun z => ?_
    rcases z with ⟨c, _⟩
    change fromInt (aug c) = intHomologyMk F 0 ⟨c, trivial⟩
    have hpt : ∀ v : F _⦋0⦌, intHomologyMk F 0 ⟨Finsupp.single v 1, trivial⟩ =
        intHomologyMk F 0 ⟨Finsupp.single f₀ 1, trivial⟩ := fun v => by
      rw [← sub_eq_zero, ← map_sub]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      let s : F.PtSimplex 0 f₀ := { map := SSet.yonedaEquiv.symm v, comm := boundary.hom_ext₀ }
      obtain ⟨R⟩ := kanPiMk_eq_iff.mp (h0.elim (kanPiMk RelativeMorphism.const) (kanPiMk s))
      let e : F _⦋1⦌ := SSet.yonedaEquiv R.map
      have hd0 : F.δ 0 e = f₀ := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, R.δ_castSucc_map]
        exact SSet.yonedaEquiv_const f₀
      have hd1 : F.δ 1 e = v := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, show (1 : Fin 2) = (Fin.last 0).succ from rfl, R.δ_succ_map]
        exact SSet.yonedaEquiv.apply_symm_apply v
      refine ⟨Finsupp.single e (-1), Subtype.ext ?_⟩
      change intBoundary F 0 (Finsupp.single e (-1)) = Finsupp.single v 1 - Finsupp.single f₀ 1
      rw [intBoundary_single, Fin.sum_univ_two, hd0, hd1]; simp [sub_eq_add_neg, add_comm]
    refine Finsupp.induction_linear c (by simp only [map_zero]; rfl) (fun u v hu hv => ?_) (fun v a => ?_)
    · change fromInt (aug (u + v)) = intHomologyMk F 0 (⟨u, trivial⟩ + ⟨v, trivial⟩)
      rw [map_add, map_add, map_add, hu, hv]
    · have haug : aug (Finsupp.single v a) = a := by simp [aug]
      rw [haug]
      change a • intHomologyMk F 0 ⟨Finsupp.single f₀ 1, trivial⟩ =
        intHomologyMk F 0 ⟨Finsupp.single v a, trivial⟩
      rw [← hpt v, ← map_smul]; congr 1; apply Subtype.ext; simp [Finsupp.smul_single]

private def tensor_int_homology_equiv (K : IntChainComplex.{0}) {M : Type} [AddCommGroup M]
    (eM : M ≃+ ℤ) (r : ℕ) : (K.tensor M).Homology r ≃ₗ[ℤ] K.Homology r := by
  let eM' : M ≃ₗ[ℤ] ℤ := eM.toIntLinearEquiv
  let eC (n : ℕ) : (K.tensor M).C n ≃ₗ[ℤ] K.C n :=
    ((TensorProduct.congr (LinearEquiv.refl ℤ (K.C n)) eM').trans (TensorProduct.rid ℤ (K.C n))).toAddEquiv.toIntLinearEquiv
  have hd : ∀ n x, eC n ((K.tensor M).d n x) = K.d n (eC (n + 1) x) := fun n x =>
    TensorProduct.induction_on x (by simp) (fun a m => by
      change (eM' m) • K.d n a = K.d n ((eM' m) • a); rw [map_smul])
      (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, hu, hv])
  let eCyc : (K.tensor M).cycles r ≃ₗ[ℤ] K.cycles r :=
    LinearEquiv.ofLinearMap
      ((eC r).toLinearMap.comp ((K.tensor M).cycles r).subtype |>.codRestrict (K.cycles r) fun x => by
        cases r with
        | zero => trivial
        | succ k => change K.d k (eC (k + 1) x.1) = 0; rw [← hd k x.1, show (K.tensor M).d k x.1 = 0 from x.2, map_zero])
      ((eC r).symm.toLinearMap.comp (K.cycles r).subtype |>.codRestrict ((K.tensor M).cycles r) fun y => by
        cases r with
        | zero => trivial
        | succ k =>
          change (K.tensor M).d k ((eC (k + 1)).symm y.1) = 0
          apply (eC k).injective; rw [hd k, LinearEquiv.apply_symm_apply, map_zero]; exact y.2)
      (LinearMap.ext fun y => Subtype.ext (LinearEquiv.apply_symm_apply (eC r) y.1))
      (LinearMap.ext fun x => Subtype.ext (LinearEquiv.symm_apply_apply (eC r) x.1))
  refine Submodule.Quotient.equiv _ _ eCyc ?_
  ext ⟨y, hy⟩; simp only [Submodule.mem_map]; constructor
  · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
    exact ⟨eC (r + 1) w, Subtype.ext <| (hd r w).symm.trans ((congrArg (eC r) (congrArg Subtype.val hw)).trans (congrArg Subtype.val hxy))⟩
  · rintro ⟨w, hw⟩
    refine ⟨⟨(eC r).symm y, by
      cases r with
      | zero => trivial
      | succ k =>
        change (K.tensor M).d k ((eC (k + 1)).symm y) = 0
        apply (eC k).injective; rw [hd k, LinearEquiv.apply_symm_apply, map_zero]; exact hy⟩,
      ⟨(eC (r + 1)).symm w, Subtype.ext <| (eC r).injective <| by
        change eC r ((K.tensor M).d r ((eC (r + 1)).symm w)) = eC r ((eC r).symm y)
        rw [hd r, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact congrArg Subtype.val hw⟩,
      Subtype.ext (LinearEquiv.apply_symm_apply (eC r) y)⟩

lemma fg_base_of_triv {E B F : SSet.{0}} (p : E ⟶ B) (d : ℕ)
    (eF0 : IntHomology F 0 ≃ₗ[ℤ] ℤ)
    (htriv : ∀ q ≤ d, ∃ (triv : ∀ {r : ℕ} (b : B _⦋r⦌),
      IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (q + r) ≃ₗ[ℤ] IntHomology F q),
      (∀ {r : ℕ} {b₁ b₂ : B _⦋r⦌} (h : b₁ = b₂) (x), triv b₂ (intRelHomologyCongr p h (q + r) x) = triv b₁ x) ∧
      (∀ {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) (x),
        triv (B.δ i b) (facePullbackRelProj p b i (q + r) x) = ((-1 : ℤ) ^ (i : ℕ)) • triv b x))
    (hE : ∀ n ≤ d, Module.Finite ℤ (IntHomology E n))
    (hF : ∀ q ≤ d, Module.Finite ℤ (IntHomology F q)) :
    ∀ r ≤ d, Module.Finite ℤ (IntHomology B r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    have hE2_lt : ∀ p' : ℕ, p' + 2 ≤ r → Module.Finite ℤ ((serreIntChainComplex p).E 2 p' (r - 1 - p')) :=
      fun p' hp' => by
        obtain ⟨triv, hc, hf⟩ := htriv (r - 1 - p') (by omega)
        have hBp' : Module.Finite ℤ ((intNormComplex B).Homology p') := by
          have := ih p' (by omega) (by omega); exact Module.Finite.equiv (intNormHomologyEquiv B p').symm
        have hBp'1 : ∀ k, p' = k + 1 → Module.Finite ℤ ((intNormComplex B).Homology k) := fun k hk => by
          have := ih k (by omega) (by omega); exact Module.Finite.equiv (intNormHomologyEquiv B k).symm
        have hFq : Module.Finite ℤ (IntHomology F (r - 1 - p')) := hF (r - 1 - p') (by omega)
        have hFq' : @Module.Finite ℤ (IntHomology F (r - 1 - p')) _ _ (AddCommGroup.toIntModule _) :=
          @Module.Finite.equiv ℤ (IntHomology F (r - 1 - p')) (IntHomology F (r - 1 - p')) _ _ _ _
            (AddCommGroup.toIntModule _) hFq ((AddEquiv.refl (IntHomology F (r - 1 - p'))).toIntLinearEquiv)
        have hT := @IntChainComplex.fg_homology_tensor_of_fg (intNormComplex B) (fun _ => inferInstance)
          (IntHomology F (r - 1 - p')) _ hFq' p' hBp' hBp'1
        exact Module.Finite.equiv (serreIntE2_equiv_of_triv p (r - 1 - p') triv hc hf p').symm
    have hTot : Module.Finite ℤ ((serreIntChainComplex p).Homology r) := by
      have := hE r hr; exact Module.Finite.equiv (serreIntChainComplex_homologyEquiv p r).symm
    have hE2_r0 := (serreIntChainComplex p).fg_base_of_fg_total_and_E2 r hE2_lt
    obtain ⟨triv0, hc0, hf0⟩ := htriv 0 (Nat.zero_le d)
    have eB : (serreIntChainComplex p).E 2 r 0 ≃ₗ[ℤ] IntHomology B r :=
      (serreIntE2_equiv_of_triv p 0 triv0 hc0 hf0 r).trans
        ((tensor_int_homology_equiv (intNormComplex B) eF0.toAddEquiv r).trans (intNormHomologyEquiv B r))
    exact Module.Finite.equiv eB

/-! ### 3. Product Finite-Generation Theorem (Arbitrary Base `B`) -/

private def isoRelHomologyEquiv {X Y : SSet.{0}} {A : X.Subcomplex} {B : Y.Subcomplex}
    (e : X ≅ Y) (hA : ∀ m (σ : X.obj m), σ ∈ A.obj m → e.hom.app m σ ∈ B.obj m)
    (hB : ∀ m (σ : Y.obj m), σ ∈ B.obj m → e.inv.app m σ ∈ A.obj m) (n : ℕ) :
    IntRelHomology X A n ≃ₗ[ℤ] IntRelHomology Y B n :=
  LinearEquiv.ofLinearMap (intRelHomologyMap e.hom hA n) (intRelHomologyMap e.inv hB n)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intRelHomologyMk Y B n)
      (Subtype.ext <| (intChainMap_comp e.inv e.hom n _).symm.trans (by rw [e.inv_hom_id]; exact intChainMap_id Y n _)))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intRelHomologyMk X A n)
      (Subtype.ext <| (intChainMap_comp e.hom e.inv n _).symm.trans (by rw [e.hom_inv_id]; exact intChainMap_id X n _)))

/-- For arbitrary simplicial sets `B, F : SSet.{0}`, if `H_p(B; ℤ)` and `H_q(F; ℤ)` are finitely
generated for `p, q ≤ d`, then `H_n(B ⊗ F; ℤ)` is finitely generated for all `n ≤ d`. -/
theorem prod_intHomology_fg (B F : SSet.{0}) (d : ℕ)
    (hB : ∀ p ≤ d, Module.Finite ℤ (IntHomology B p))
    (hF : ∀ q ≤ d, Module.Finite ℤ (IntHomology F q)) :
    ∀ n ≤ d, Module.Finite ℤ (IntHomology (B ⊗ F) n) := by
  let p : B ⊗ F ⟶ B := fst B F
  let toProd {r : ℕ} (b : B _⦋r⦌) : simplexPullback p b ⟶ Δ[r] ⊗ F :=
    { app := fun _ => TypeCat.ofHom fun x => (x.1.2, x.1.1.2), naturality := fun _ _ _ => rfl }
  let fromProd {r : ℕ} (b : B _⦋r⦌) : Δ[r] ⊗ F ⟶ simplexPullback p b :=
    { app := fun _ => TypeCat.ofHom fun u => ⟨((B.map (stdSimplex.objEquiv u.1).op b, u.2), u.1), rfl⟩
      naturality := fun _ _ ψ => by
        ext ⟨s, y⟩; apply Subtype.ext; refine Prod.ext (Prod.ext ?_ rfl) rfl
        change B.map (stdSimplex.objEquiv ((Δ[r]).map ψ s)).op b = B.map ψ (B.map (stdSimplex.objEquiv s).op b)
        have h : (stdSimplex.objEquiv s).op ≫ ψ = (stdSimplex.objEquiv ((Δ[r]).map ψ s)).op := Quiver.Hom.unop_inj rfl
        rw [← h, B.map_comp]; rfl }
  let iso {r : ℕ} (b : B _⦋r⦌) : simplexPullback p b ≅ Δ[r] ⊗ F :=
    { hom := toProd b, inv := fromProd b
      hom_inv_id := by ext _ x; apply Subtype.ext; exact Prod.ext (Prod.ext x.2.symm rfl) rfl
      inv_hom_id := by apply NatTrans.ext; funext _; ext ⟨_, _⟩; rfl }
  refine fg_total_of_triv p d (fun q _ => ?_) hB hF
  let triv {r : ℕ} (b : B _⦋r⦌) :
      IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (q + r) ≃ₗ[ℤ] IntHomology F q :=
    (isoRelHomologyEquiv (iso b) (fun _ _ h => h) (fun _ _ h => h) (q + r)).trans (simplexRelSuspEquiv r q F)
  refine ⟨triv, fun {r} {b₁ b₂} h x => by subst h; rfl, fun {r} b i x => ?_⟩
  change simplexRelSuspEquiv r q F (intRelHomologyMap (toProd (B.δ i b)) (fun _ _ h => h) (q + r) (facePullbackRelProj p b i (q + r) x)) =
    ((-1 : ℤ) ^ (i : ℕ)) • simplexRelSuspEquiv (r + 1) q F (intRelHomologyMap (toProd b) (fun _ _ h => h) (q + (r + 1)) x)
  rw [← facePullbackRelProj_fiberwise_comm p b i q (toProd b) (by ext _ _; rfl) (toProd (B.δ i b)) (by ext _ _; rfl)
    (by apply NatTrans.ext; funext _; ext _; rfl) x]
  exact simplexFaceProj_eq_sign r i q F _

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
