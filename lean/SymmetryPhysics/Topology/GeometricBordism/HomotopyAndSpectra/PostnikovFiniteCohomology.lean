/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialPostnikov
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.EMFiniteTypeCohomology
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumCohomologyCore
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.OmegaSpectrumCohomology
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.AdamsTowerCore

/-!
# Stable-Range Postnikov Finite-Type Cohomology and Adams Stage Invariants

1. `postnikovProj_cohomology_bijective` & `stableRange_mod2_cohomology_finite`: finite-dimensional
   `H̃^q(X, x₀; 𝔽₂)` (`q < 2 * m`) for `(m - 1)`-connected Kan complexes with f.g. `π_{j+2}`.
2. `loopCohomologyMap_bijective`: bijectivity of left loop cohomology suspension in the Serre range.
3. `IsAdamsStage`, `omegaMonoSing_isAdamsStage`, `genEM_isAdamsStage`, `shift_hofib_isAdamsStage`,
   `omegaSpectrum_coh_finite`, `spectrumMod2Cohomology_finiteType`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra MonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open StableHomotopy SingSpectrum KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop
  KanLoop KanLoopPi Mod2CapProduct NormalizedCochains SteenrodCupI TransgressionSS SimplicialSerre
  SerreE2Edge SerreExact SimplicialPostnikov EMFiniteType KanSpectrumHofib KanSpectra
  KanSpectrumEM KanSpectrumGenEM ReducedSSetCohomology SpectrumCohomology MonoKanSpectrum
  OmegaSpectrification OmegaSpectrumCohomology KanSpectrumCohomologyLES AdamsTowerCore

namespace SymmetryPhysics.Topology.GeometricBordism.PostnikovFiniteCohomology

/-! ### 1. Postnikov Cohomology Comparison and Stable-Range Finite-Type -/

section PostnikovStableFinite

/-- In degrees `q + 1 ≤ n`, `postnikovProj X n : X ⟶ P_n X` induces a bijection on `H^q(-; 𝔽₂)`. -/
theorem postnikovProj_cohomology_bijective (X : SSet.{0}) {n q : ℕ} (hq : q + 1 ≤ n) :
    Function.Bijective (Mod2CapProduct.cohomologyMap (postnikovProj X n) q) := by
  let e := fun k (hk : k ≤ n) => postnikovProjEquiv X n k hk
  have he_δ : ∀ (k : ℕ) (hk : k + 1 ≤ n) (i : Fin (k + 2)) (σ : (postnikovStage X n) _⦋k + 1⦌),
      (e k (by omega)).symm ((postnikovStage X n).δ i σ) = X.δ i ((e (k + 1) hk).symm σ) := fun k hk i σ => by
    apply (e k (by omega)).injective; rw [Equiv.apply_symm_apply]
    have hnat := ConcreteCategory.congr_hom ((postnikovProj X n).naturality (SimplexCategory.δ i).op)
      ((e (k + 1) hk).symm σ)
    exact (congrArg ((postnikovStage X n).δ i) ((e (k + 1) hk).apply_symm_apply σ).symm).trans hnat.symm
  constructor
  · intro u v huv
    refine Submodule.Quotient.induction_on _ u (fun α => Submodule.Quotient.induction_on _ v fun β h => ?_) huv
    have hsub : Mod2CapProduct.cohomologyMap (postnikovProj X n) q (cohomologyMk (postnikovStage X n) q (α - β)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]; exact h
    have hmem : (⟨fun τ => (α - β).1 ((postnikovProj X n).app (op ⦋q⦌) τ), by
        change Mod2CapProduct.coboundary X q _ = 0; funext σ
        have h0 : ∑ i : Fin (q + 2), (α - β).1 ((postnikovStage X n).δ i ((postnikovProj X n).app (op ⦋q + 1⦌) σ)) = 0 :=
          congrFun (α - β).2 ((postnikovProj X n).app (op ⦋q + 1⦌) σ)
        change ∑ i : Fin (q + 2), (α - β).1 ((postnikovProj X n).app (op ⦋q⦌) (X.δ i σ)) = 0
        rw [← h0]; exact Finset.sum_congr rfl fun i _ => congrArg (α - β).1
          (ConcreteCategory.congr_hom ((postnikovProj X n).naturality (SimplexCategory.δ i).op) σ)⟩ :
        Mod2CapProduct.cocycles X q) ∈ Mod2CapProduct.coboundaries X q := (Submodule.Quotient.mk_eq_zero _).mp hsub
    suffices α - β ∈ Mod2CapProduct.coboundaries (postnikovStage X n) q by
      exact sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr this)
    cases q with
    | zero =>
      rw [Mod2CapProduct.coboundaries, Submodule.mem_bot] at hmem ⊢
      apply Subtype.ext; funext τ
      have h' := congrFun (congrArg Subtype.val hmem) ((e 0 (by omega)).symm τ)
      change (α - β).1 ((e 0 (by omega)) ((e 0 (by omega)).symm τ)) = 0 at h'
      rwa [Equiv.apply_symm_apply] at h'
    | succ q' =>
      rw [Mod2CapProduct.coboundaries, LinearMap.mem_range] at hmem ⊢
      rcases hmem with ⟨γ, hγ⟩
      refine ⟨fun τ => γ ((e q' (by omega)).symm τ), Subtype.ext (funext fun σ => ?_)⟩
      change (∑ i : Fin (q' + 2), γ ((e q' (by omega)).symm ((postnikovStage X n).δ i σ))) = (α - β).1 σ
      have h' := congrFun (congrArg Subtype.val hγ) ((e (q' + 1) (by omega)).symm σ)
      change (∑ i : Fin (q' + 2), γ (X.δ i ((e (q' + 1) (by omega)).symm σ))) =
        (α - β).1 ((e (q' + 1) (by omega)) ((e (q' + 1) (by omega)).symm σ)) at h'
      rw [Equiv.apply_symm_apply] at h'; rw [← h']
      exact Finset.sum_congr rfl fun i _ => congrArg γ (he_δ q' (by omega) i σ)
  · intro y
    refine Submodule.Quotient.induction_on _ y fun α => ?_
    let β : Mod2Cochain (postnikovStage X n) q := fun τ => α.1 ((e q (by omega)).symm τ)
    have hβ : β ∈ Mod2CapProduct.cocycles (postnikovStage X n) q := funext fun σ => by
      have h0 : ∑ i : Fin (q + 2), α.1 (X.δ i ((e (q + 1) hq).symm σ)) = 0 := congrFun α.2 ((e (q + 1) hq).symm σ)
      change (∑ i : Fin (q + 2), α.1 ((e q (by omega)).symm ((postnikovStage X n).δ i σ))) = 0
      rw [← h0]; exact Finset.sum_congr rfl fun i _ => congrArg α.1 (he_δ q hq i σ)
    refine ⟨cohomologyMk (postnikovStage X n) q ⟨β, hβ⟩, congrArg (cohomologyMk X q) (Subtype.ext (funext fun τ => ?_))⟩
    exact congrArg α.1 ((e q (by omega)).symm_apply_apply τ)

lemma module_finite_of_finite_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M] :
    Module.Finite (ZMod 2) M := by
  let _ : Fintype M := Fintype.ofFinite M
  exact Module.Finite.of_surjective (Finsupp.linearCombination (ZMod 2) (id : M → M))
    fun x => ⟨Finsupp.single x 1, by simp⟩

lemma finite_of_module_finite_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] : Finite M := Module.finite_of_finite (ZMod 2)

lemma h0_finite_of_connected {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (h0 : Subsingleton (kanPi X x₀ 0)) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology X 0) :=
  Module.Finite.of_surjective
    ({ toFun := fun c : ZMod 2 => c • SimplicialSerre.cohomologyOne X
       map_add' := fun _ _ => add_smul _ _ _
       map_smul' := fun _ _ => smul_assoc _ _ _ } : ZMod 2 →ₗ[ZMod 2] Mod2CapProduct.Cohomology X 0)
    fun u => ⟨evalAtBasepoint x₀ u, (h0_eq_smul_one_of_connected x₀ h0 u).symm⟩

lemma module_finite_of_exact_zmod2 {A B C : Type} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
    (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (hex : LinearMap.range f = LinearMap.ker g)
    [Module.Finite (ZMod 2) A] [Module.Finite (ZMod 2) C] : Module.Finite (ZMod 2) B := by
  have : Finite A := finite_of_module_finite_zmod2
  have : Finite C := finite_of_module_finite_zmod2
  have : Finite B := finite_of_zmod2_exact f g hex
  exact module_finite_of_finite_zmod2

/-- **Stable-range Postnikov finite-type:** for an `(m - 1)`-connected Kan complex `X` (`m ≥ 2`)
with finitely generated `π_{j+2}(X)`, `H̃^q(X, x₀; 𝔽₂)` is finite-dimensional for `q < 2 * m`. -/
theorem stableRange_mod2_cohomology_finite {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    {m : ℕ} (hm : 2 ≤ m) (hconn : ∀ j < m, Subsingleton (kanPi X x₀ j))
    (hfg : ∀ j, AddGroup.FG (Additive (kanPi X x₀ (j + 2))))
    (q : ℕ) (hq : q < 2 * m) :
    Module.Finite (ZMod 2) (ReducedCohomology X x₀ q) := by
  have hstage : ∀ k : ℕ, ∀ r < 2 * m,
      Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (postnikovStage X (m - 1 + k)) r) := by
    intro k; induction k with
    | zero =>
      intro r _
      have hPconn : ∀ j, Subsingleton (kanPi (postnikovStage X (m - 1 + 0)) (postnikovBase X (m - 1 + 0) x₀) j) := fun j =>
        if hj : j < m then
          (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (n := m - 1 + 0) (by omega))).subsingleton_congr.mp (hconn j hj)
        else postnikovStage_kanPi_subsingleton x₀ (by omega)
      cases r with
      | zero => exact h0_finite_of_connected (postnikovBase X (m - 1 + 0) x₀) (hPconn 0)
      | succ r' =>
        have : Subsingleton (Mod2CapProduct.Cohomology (postnikovStage X (m - 1 + 0)) (r' + 1)) :=
          (simpCohomologyZMod2Equiv _ (r' + 1)).toEquiv.subsingleton_congr.mp
            (hurewicz_cohomology_vanish (ZMod 2) (postnikovBase X (m - 1 + 0) x₀) (Nat.succ_pos r')
              (Nat.lt_succ_self (r' + 1)) (fun j _ => hPconn j))
        exact module_finite_of_finite_zmod2
    | succ k ih =>
      intro r hr
      let n' := m - 2 + k
      have hn_eq : m - 1 + k = n' + 1 := by omega
      have hn1_eq : m - 1 + (k + 1) = n' + 2 := by omega
      rw [hn1_eq]
      cases r with
      | zero =>
        exact h0_finite_of_connected (postnikovBase X (n' + 2) x₀)
          ((Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (n := n' + 2) (by omega))).subsingleton_congr.mp (hconn 0 (by omega)))
      | succ r' =>
        let p := postnikovStep X (n' + 1); let b₀ := postnikovBase X (n' + 1) x₀; let f₀ := postnikovFiberBase X (n' + 1) x₀
        have hB : ∀ j < m, Subsingleton (kanPi (postnikovStage X (n' + 1)) b₀ j) := fun j hj =>
          (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (n := n' + 1) (by omega))).subsingleton_congr.mp (hconn j hj)
        have hF0 : Subsingleton (kanPi (postnikovFiber X (n' + 1) x₀) f₀ 0) :=
          postnikovFiber_kanPi_subsingleton x₀ (n' + 1) 0 (by omega)
        have hFcoh : ∀ t, 0 < t → t < n' + 2 → Subsingleton (Mod2CapProduct.Cohomology (postnikovFiber X (n' + 1) x₀ : SSet.{0}) t) :=
          fun t ht0 htn => (simpCohomologyZMod2Equiv _ t).toEquiv.subsingleton_congr.mp
            (hurewicz_cohomology_vanish (ZMod 2) f₀ ht0 htn (fun j hj => postnikovFiber_kanPi_subsingleton x₀ (n' + 1) j (by omega)))
        have hex := serre_exact_at_total p b₀ hm hB f₀ hF0 hFcoh (k := r' + 1) (Nat.succ_pos r') (by omega)
        have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (postnikovStage X (n' + 1)) (r' + 1)) := by
          rw [← hn_eq]; exact ih (r' + 1) hr
        have : AddGroup.FG (Additive (kanPi X x₀ (n' + 2))) := hfg n'
        have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (Additive (kanPi X x₀ (n' + 2))) (n' + 2)) (r' + 1)) :=
          em_mod2_cohomology_finite (Additive (kanPi X x₀ (n' + 2))) (n' + 2) (by omega) (r' + 1)
        have : Finite (Mod2CapProduct.Cohomology (simplicialEM (Additive (kanPi X x₀ (n' + 2))) (n' + 2)) (r' + 1)) :=
          finite_of_module_finite_zmod2
        have : Finite (Mod2CapProduct.Cohomology (postnikovFiber X (n' + 1) x₀ : SSet.{0}) (r' + 1)) :=
          Finite.of_equiv _ (postnikovFiberSucc_mod2_equiv x₀ n' (r' + 1)).toEquiv
        have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (postnikovFiber X (n' + 1) x₀ : SSet.{0}) (r' + 1)) :=
          module_finite_of_finite_zmod2
        exact module_finite_of_exact_zmod2 (Mod2CapProduct.cohomologyMap p (r' + 1))
          (Mod2CapProduct.cohomologyMap (kanFiber p b₀).ι (r' + 1)) hex
  have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (postnikovStage X (m - 1 + (q + 1))) q) := hstage (q + 1) q hq
  have : Finite (Mod2CapProduct.Cohomology (postnikovStage X (m - 1 + (q + 1))) q) := finite_of_module_finite_zmod2
  have : Finite (Mod2CapProduct.Cohomology X q) :=
    Finite.of_surjective _ (postnikovProj_cohomology_bijective X (n := m - 1 + (q + 1)) (by omega)).2
  have : Finite (ReducedCohomology X x₀ q) := Finite.of_injective _ (reducedToMod2_injective X x₀ q)
  exact module_finite_of_finite_zmod2

end PostnikovStableFinite

/-! ### 2. Left Loop Cohomology Suspension Bijectivity in the Serre Range -/

section LeftLoopSuspension

private def kanLoopIsoPathFiber (Y : SSet.{0}) (y₀ : Y _⦋0⦌) :
    kanLoopSpace Y y₀ ≅ (fiberSubcomplex (kanPathProj Y y₀) y₀ : SSet.{0}) where
  hom := { app := fun _ => TypeCat.ofHom fun σ => ⟨⟨σ.1, σ.2.1⟩, (kanFiber_mem_iff (kanPathProj Y y₀) y₀ _).mpr σ.2.2⟩, naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom fun τ => ⟨τ.1.1, τ.1.2, (kanFiber_mem_iff (kanPathProj Y y₀) y₀ _).mp τ.2⟩, naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl; inv_hom_id := rfl

private lemma kanPathSpace_pi_subsingleton (Y : SSet.{0}) [KanComplex Y] (y₀ : Y _⦋0⦌) (k : ℕ) :
    Subsingleton (kanPi (kanPathSpace Y y₀) (kanPathBase Y y₀) k) := by
  refine ⟨fun a b => ?_⟩
  have hconst : ∀ u : kanPi (kanPathSpace Y y₀) (kanPathBase Y y₀) k, u = kanPiMk RelativeMorphism.const := fun u =>
    Quot.inductionOn u fun s => (Quot.sound (⟨({
      h := (s.map ▷ Δ[1]) ≫ (kanPathSpace_contractible Y y₀).h
      h₀ := by
        rw [← Category.assoc]
        have hnat : (ι₀ : Δ[k] ⟶ Δ[k] ⊗ Δ[1]) ≫ (s.map ▷ Δ[1]) = s.map ≫ ι₀ := rfl
        rw [hnat, Category.assoc, (kanPathSpace_contractible Y y₀).h₀]
        ext q _; exact (const_app_eq _ _ _ q.unop _).trans (const_app_eq _ _ _ q.unop _).symm
      h₁ := by
        rw [← Category.assoc]
        have hnat : (ι₁ : Δ[k] ⟶ Δ[k] ⊗ Δ[1]) ≫ (s.map ▷ Δ[1]) = s.map ≫ ι₁ := rfl
        rw [hnat, Category.assoc, (kanPathSpace_contractible Y y₀).h₁, Category.comp_id]
      rel := by
        ext q ⟨⟨σ, hσ⟩, τ⟩; apply Subtype.ext
        have hs : s.map.app q σ = KanLoop.constSimplex (kanPathSpace Y y₀) (kanPathBase Y y₀) q.unop :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app s.comm q) ⟨σ, hσ⟩).trans (const_app_eq _ _ _ q.unop _)
        change ((kanPathSpace_contractible Y y₀).h.app q (s.map.app q σ, τ)).1 = _
        rw [hs]
        change Y.map _ (Y.map (shiftMap (toZero q.unop)).op (KanLoop.constSimplex Y y₀ ⦋1⦌)) =
          (KanLoop.constSimplex (kanPathSpace Y y₀) (kanPathBase Y y₀) q.unop).1
        rw [constSimplex_map, constSimplex_map]; exact (constSimplex_map Y y₀ _).symm } :
      SSet.RelativeMorphism.Homotopy RelativeMorphism.const s)⟩)).symm
  exact (hconst a).trans (hconst b).symm

/-- Cochain-level transgression: `loopCohomologyMap Y y₀ m x` transgresses to `x` along `P Y ⟶ Y`. -/
theorem loopCohomologyMap_isTransgression (Y : SSet.{0}) (y₀ : Y _⦋0⦌) (m : ℕ)
    (x : ReducedCohomology Y y₀ (m + 1)) :
    IsTransgression (kanPathProj Y y₀) y₀ m
      (Mod2CapProduct.cohomologyMap (kanLoopIsoPathFiber Y y₀).inv m
        (reducedToMod2 (kanLoopSpace Y y₀) (kanLoopBase Y y₀) m (loopCohomologyMap Y y₀ m x)))
      (reducedToMod2 Y y₀ (m + 1) x) := by
  refine Submodule.Quotient.induction_on _ x fun α => ?_; unfold IsTransgression
  have hα_coc : α.1 ∈ Mod2CapProduct.cocycles Y (m + 1) := by
    change Mod2CapProduct.coboundary Y (m + 1) α.1 = 0; rw [← coboundary_sset_eq]; exact α.2.2
  have hα_rel : α.1 ∈ relCochains Y (basepointSubcomplex Y y₀) (m + 1) := funext fun σ => by
    change α.1 σ.1 = 0; rw [congrArg Subtype.val (basepointSubcomplex_eq_simplex Y y₀ (m + 1) σ)]; exact α.2.1
  have hsymm : (relToAbsBasepointEquiv Y y₀ m).symm (reducedToMod2 Y y₀ (m + 1) (Submodule.Quotient.mk α)) =
      relCohomologyMk Y (basepointSubcomplex Y y₀) (m + 1) ⟨α.1, hα_rel, hα_coc⟩ :=
    (relToAbsBasepointEquiv Y y₀ m).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  change coboundaryConnect (kanPathSpace Y y₀) (fiberSubcomplex (kanPathProj Y y₀) y₀) m
      (cohomologyMk _ m ⟨fun τ => α.1 τ.1.1, _⟩) =
    pairRelMap (kanPathProj Y y₀) (fun _ _ h => h) (m + 1)
      ((relToAbsBasepointEquiv Y y₀ m).symm (reducedToMod2 Y y₀ (m + 1) (Submodule.Quotient.mk α)))
  rw [hsymm]
  change relCohomologyMk (kanPathSpace Y y₀) (fiberSubcomplex (kanPathProj Y y₀) y₀) (m + 1) _ =
    relCohomologyMk (kanPathSpace Y y₀) (fiberSubcomplex (kanPathProj Y y₀) y₀) (m + 1) _
  rw [← sub_eq_zero, ← map_sub, relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let ζ : Mod2Cochain (kanPathSpace Y y₀) m :=
    extendZero (kanPathSpace Y y₀) (fiberSubcomplex (kanPathProj Y y₀) y₀) m (fun τ => α.1 τ.1.1) + fun γ => α.1 γ.1
  refine ⟨⟨ζ, funext fun γ => ?_⟩, Subtype.ext (funext fun γ => ?_)⟩
  · change extendZero (kanPathSpace Y y₀) (fiberSubcomplex (kanPathProj Y y₀) y₀) m (fun τ => α.1 τ.1.1) γ.1 + α.1 γ.1.1 = 0
    simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk, dif_pos γ.2]; exact zmod2_add_self (α.1 γ.1.1)
  · change Mod2CapProduct.coboundary (kanPathSpace Y y₀) m ζ γ =
      Mod2CapProduct.coboundary (kanPathSpace Y y₀) m (extendZero _ _ m (fun τ => α.1 τ.1.1)) γ - α.1 (faceZero γ.1)
    rw [map_add, Pi.add_apply, zmod2_sub_eq_add]; congr 1
    have h0 : Mod2CapProduct.coboundary Y (m + 1) α.1 γ.1 = 0 := congrFun hα_coc γ.1
    rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_succ] at h0
    have hsum : Mod2CapProduct.coboundary (kanPathSpace Y y₀) m (fun γ => α.1 γ.1) γ =
        ∑ j : Fin (m + 2), α.1 (Y.δ j.succ γ.1) := by
      rw [Mod2CapProduct.coboundary_apply]
      exact Finset.sum_congr rfl fun j _ => by change α.1 (Y.map (shiftMap (SimplexCategory.δ j)).op γ.1) = _; rw [shiftMap_δ]; rfl
    rw [hsum]; exact (CharTwo.add_eq_zero.mp h0).symm

/-- In the Serre range `1 ≤ m`, `m + 1 < 2 * k - 1`, `loopCohomologyMap Y y₀ m` is bijective. -/
theorem loopCohomologyMap_bijective {Y : SSet.{0}} [KanComplex Y] (y₀ : Y _⦋0⦌)
    {k m : ℕ} (hk : 2 ≤ k) (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j))
    (hm1 : 1 ≤ m) (hmk : m + 1 < 2 * k - 1) :
    Function.Bijective (loopCohomologyMap Y y₀ m) := by
  let iso := kanLoopIsoPathFiber Y y₀
  let f₀ : (kanFiber (kanPathProj Y y₀) y₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopBase Y y₀)
  have hiso_coh : ∀ q, Function.Bijective (Mod2CapProduct.cohomologyMap iso.inv q) := fun q =>
    ⟨fun a b h => by
      have h1 : ∀ u, Mod2CapProduct.cohomologyMap iso.hom q (Mod2CapProduct.cohomologyMap iso.inv q u) = u := fun u =>
        Submodule.Quotient.induction_on _ u fun _ => rfl
      rw [← h1 a, ← h1 b, h],
     fun y => ⟨Mod2CapProduct.cohomologyMap iso.hom q y, Submodule.Quotient.induction_on _ y fun _ => rfl⟩⟩
  have hFpi : ∀ j < k - 1, Subsingleton (kanPi (kanFiber (kanPathProj Y y₀) y₀) f₀ j) := fun j hj => by
    have hL : Subsingleton (kanPi (kanLoopSpace Y y₀) (kanLoopBase Y y₀) j) :=
      (kanLoopPiEquiv Y y₀ j).subsingleton_congr.mpr (hY (j + 1) (by omega))
    let invM : (kanFiber (kanPathProj Y y₀) y₀ : SSet.{0}) ⟶ kanLoopSpace Y y₀ := iso.inv
    let homM : kanLoopSpace Y y₀ ⟶ (kanFiber (kanPathProj Y y₀) y₀ : SSet.{0}) := iso.hom
    have hinj : Function.Injective (kanPiMap invM (rfl : invM.app (op ⦋0⦌) f₀ = kanLoopBase Y y₀) j) := fun a b hab => by
      have h1 : ∀ u, kanPiMap homM rfl j (kanPiMap invM rfl j u) = u := fun u =>
        (kanPiMap_comp invM rfl homM rfl j u).symm.trans (kanPiMap_id f₀ j u)
      rw [← h1 a, ← h1 b, hab]
    exact ⟨fun a b => hinj (hL.elim _ _)⟩
  have hFcoh : ∀ q, 0 < q → q < k - 1 → Subsingleton (Mod2CapProduct.Cohomology (kanFiber (kanPathProj Y y₀) y₀ : SSet.{0}) q) :=
    fun q hq0 hqk => (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) f₀ hq0 hqk hFpi)
  have hPcoh : ∀ q, 0 < q → Subsingleton (Mod2CapProduct.Cohomology (kanPathSpace Y y₀) q) := fun q hq =>
    (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (kanPathBase Y y₀) hq (Nat.lt_succ_self q)
        (fun j _ => kanPathSpace_pi_subsingleton Y y₀ j))
  let τP := serreTransgression (kanPathProj Y y₀) y₀ hk hY f₀ (hFpi 0 (by omega)) hFcoh hm1 (by omega)
  have hτP_bij : Function.Bijective τP := by
    refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_), fun y => ?_⟩
    · rw [← serre_exact_at_fiber (kanPathProj Y y₀) y₀ hk hY f₀ (hFpi 0 (by omega)) hFcoh hm1 (by omega)] at hu
      rcases hu with ⟨w, rfl⟩; rw [(hPcoh m hm1).elim w 0, map_zero]; exact Submodule.zero_mem _
    · have hy : y ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (kanPathProj Y y₀) (m + 1)) := by
        rw [LinearMap.mem_ker]; exact (hPcoh (m + 1) (by omega)).elim _ 0
      rw [serre_exact_at_base (kanPathProj Y y₀) y₀ hk hY f₀ (hFpi 0 (by omega)) hFcoh hm1 (by omega)] at hy; exact hy
  have hcomp : ∀ x, τP (Mod2CapProduct.cohomologyMap iso.inv m
      (reducedToMod2 (kanLoopSpace Y y₀) (kanLoopBase Y y₀) m (loopCohomologyMap Y y₀ m x))) =
      reducedToMod2 Y y₀ (m + 1) x := fun x =>
    (serreTransgression_unique (kanPathProj Y y₀) y₀ hk hY f₀ (hFpi 0 (by omega)) hFcoh hm1 (by omega)
      (loopCohomologyMap_isTransgression Y y₀ m x)).symm
  have h1 := reducedToMod2_bijective_of_pos Y y₀ (show 1 ≤ m + 1 by omega)
  have h2 := (hiso_coh m).comp (reducedToMod2_bijective_of_pos (kanLoopSpace Y y₀) (kanLoopBase Y y₀) hm1)
  refine ⟨fun a b hab => h1.1 (by rw [← hcomp a, ← hcomp b, hab]), fun y => ?_⟩
  obtain ⟨x, hx⟩ := h1.2 (τP (Mod2CapProduct.cohomologyMap iso.inv m (reducedToMod2 (kanLoopSpace Y y₀) (kanLoopBase Y y₀) m y)))
  exact ⟨x, h2.1 (hτP_bij.1 ((hcomp x).trans hx))⟩

end LeftLoopSuspension

/-! ### 3. Adams Stage Invariant and Finite-Type Spectrum Cohomology -/

section AdamsStageAndFiniteType

private lemma addGroup_fg_iff_module_finite_int (G : Type*) [AddCommGroup G] :
    AddGroup.FG G ↔ Module.Finite ℤ G := by
  rw [AddGroup.fg_iff, Module.finite_def]
  constructor
  · rintro ⟨S, hS, hSfin⟩; refine ⟨hSfin.toFinset, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x ∈ AddSubgroup.closure (hSfin.toFinset : Set G) := by
      rw [Set.Finite.coe_toFinset, hS]; exact AddSubgroup.mem_top x
    exact (AddSubgroup.closure_le (K := (Submodule.span ℤ (hSfin.toFinset : Set G)).toAddSubgroup)).mpr
      Submodule.subset_span hx
  · rintro ⟨S, hS⟩; refine ⟨(S : Set G), eq_top_iff.mpr fun x _ => ?_, S.finite_toSet⟩
    have hx : x ∈ Submodule.span ℤ (S : Set G) := hS.symm ▸ Submodule.mem_top
    exact (Submodule.span_le (p := (AddSubgroup.closure (S : Set G)).toIntSubmodule)).mpr
      AddSubgroup.subset_closure hx

/-- Inductive structural invariant satisfied by every stage of a 2-primary Adams tower. -/
structure IsAdamsStage (X : KanSpectrum) : Prop where
  inj : HasInjectiveStructMaps X
  conn : HasLinearConnectivity X 0
  fg : ∀ r m, AddGroup.FG (Additive (kanPi (X.space (r + 2)) (X.base (r + 2)) (m + 2)))
  omega : ∀ r m, Function.Bijective (kanSpectrumLevelStep X (r + 2) m)

/-- Every `IsAdamsStage` spectrum has finite-dimensional mod-2 reduced cohomology in the stable range. -/
theorem IsAdamsStage.levelCohFinite {X : KanSpectrum} (hX : IsAdamsStage X)
    (r q : ℕ) (hq : q < 2 * (r + 2)) :
    Module.Finite (ZMod 2) (ReducedCohomology (X.space (r + 2)) (X.base (r + 2)) q) :=
  stableRange_mod2_cohomology_finite (X.base (r + 2)) (m := r + 2) (by omega)
    (fun j hj => hX.conn (r + 2) j (by omega)) (hX.fg r) q hq

/-- Every connective finite-type topological spectrum `E` satisfies `IsAdamsStage` on
`omegaSpectrum (monoKanSpectrum (singSpectrum E))`. -/
theorem omegaMonoSing_isAdamsStage (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) :
    IsAdamsStage (omegaSpectrum (monoKanSpectrum (singSpectrum E))) := by
  let M := monoKanSpectrum (singSpectrum E); let Q := omegaSpectrum M
  have hpi : ∀ k : ℤ, kanStableHomotopyGroup M k ≃+ stableHomotopyGroup E k := fun k =>
    (AddEquiv.ofBijective ((monoKanSpectrumProj (singSpectrum E)).inducedHom k)
      (monoKanSpectrumProj_pi_bijective (singSpectrum E) k)).trans (singSpectrumStableHomotopyEquiv E k)
  refine ⟨omegaSpectrum_hasInjectiveStructMaps M, ?_, ?_, fun r m => (omegaSpectrum_structPiMulEquiv M (r + 2) (m + 1)).bijective⟩
  · intro n j hj
    exact (omegaSpectrum_pi_equiv M n j).subsingleton_congr.mpr
      ((hpi _).toEquiv.subsingleton_congr.mpr (hConn _ (by omega)))
  · intro r m
    have : Module.Finite ℤ (stableHomotopyGroup E (((m + 2 : ℕ) : ℤ) - ((r + 2 : ℕ) : ℤ))) := hFin _
    let e : Additive (kanPi (Q.space (r + 2)) (Q.base (r + 2)) (m + 2)) ≃+
        stableHomotopyGroup E (((m + 2 : ℕ) : ℤ) - ((r + 2 : ℕ) : ℤ)) :=
      (MulEquiv.toAdditive (omegaSpectrum_pi_mulEquiv M (r + 2) (m + 1))).trans (hpi _)
    have : Module.Finite ℤ (Additive (kanPi (Q.space (r + 2)) (Q.base (r + 2)) (m + 2))) :=
      Module.Finite.equiv e.symm.toIntLinearEquiv
    exact (addGroup_fg_iff_module_finite_int _).mpr inferInstance

private def castEMSimp' {a b : ℕ} (h : a = b) : simplicialEM (ZMod 2) a ⟶ simplicialEM (ZMod 2) b :=
  h ▸ 𝟙 (simplicialEM (ZMod 2) a)
private lemma castEMSimp'_base {a b : ℕ} (h : a = b) :
    (castEMSimp' h).app (op ⦋0⦌) (simplicialEMBase (ZMod 2) a) = simplicialEMBase (ZMod 2) b := by subst h; rfl
private lemma castEMSimp'_pi_bijective {a b : ℕ} (h : a = b) (m : ℕ) :
    Function.Bijective (kanPiMonoidHom (castEMSimp' h) (castEMSimp'_base h) m).toAdditive := by
  subst h
  have hid : (⇑(kanPiMonoidHom (castEMSimp' (Eq.refl a)) (castEMSimp'_base (Eq.refl a)) m).toAdditive) = id :=
    funext fun u => congrArg Additive.ofMul (kanPiMap_id (simplicialEMBase (ZMod 2) a) (m + 1) (Additive.toMul u))
  rw [hid]; exact Function.bijective_id

/-- Every generalized mod-2 Eilenberg–MacLane spectrum `genEMKanSpectrum g` satisfies `IsAdamsStage`. -/
theorem genEM_isAdamsStage (g : ℕ → ℕ) : IsAdamsStage (genEMKanSpectrum g) := by
  refine ⟨genEMKanSpectrum_hasInjectiveStructMaps g, ?_, ?_, ?_⟩
  · intro n j hj; cases j with
    | zero =>
      refine ⟨fun a b => ?_⟩
      have hconst : ∀ u : kanPi (genEMSpace g n) (genEMSpaceBase g n) 0, u = kanPiMk RelativeMorphism.const := fun u =>
        Quot.inductionOn u fun s => Quot.sound (by
          have hcomp : ∀ d (i : Fin (g d)), Nonempty (SSet.RelativeMorphism.Homotopy
              (ptSimplexMap (genEMSpaceProj g n d i) (y₀ := simplicialEMBase (ZMod 2) (n + d)) rfl s)
              RelativeMorphism.const) := fun d i => by
            have hsub : Subsingleton (RelSimpCohomology (ZMod 2) Δ[0] ∂Δ[0] (n + d)) :=
              (simplicialEM_relRepresentability (ZMod 2) Δ[0] ∂Δ[0] (n + d)).symm.subsingleton_congr.mpr
                (simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) 0 (n + d) (by omega))
            exact (relSimplicialHomotopic_simplicialEM_iff (ZMod 2) ∂Δ[0] (n + d) _ _).mpr (by
              have h := QuotientAddGroup.eq.mp (hsub.elim
                (simplicialEM_relRepresentability (ZMod 2) Δ[0] ∂Δ[0] (n + d) (kanPiMk (ptSimplexMap (genEMSpaceProj g n d i) rfl s)))
                (simplicialEM_relRepresentability (ZMod 2) Δ[0] ∂Δ[0] (n + d) (kanPiMk RelativeMorphism.const)))
              rwa [neg_add_eq_sub] at h)
          exact ⟨{
            h := (genEMSpaceHomEquiv (Δ[0] ⊗ Δ[1]) g n).symm fun d i => (Nonempty.some (hcomp d i)).h
            h₀ := by ext q σ; funext d i; exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hcomp d i)).h₀ q) σ
            h₁ := by ext q σ; funext d i; exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hcomp d i)).h₁ q) σ
            rel := by ext q ⟨⟨σ, hσ⟩, _⟩; exact False.elim (hσ fun x => ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero x).symm⟩) }⟩)
      exact (hconst a).trans (hconst b).symm
    | succ j' =>
      have : ∀ d, Subsingleton (Fin (g d) → Additive (kanPi (simplicialEM (ZMod 2) (n + d)) (simplicialEMBase (ZMod 2) (n + d)) (j' + 1))) := fun d =>
        letI : Subsingleton (kanPi (simplicialEM (ZMod 2) (n + d)) (simplicialEMBase (ZMod 2) (n + d)) (j' + 1)) :=
          kanPi_simplicialEM_ne (ZMod 2) (by omega)
        inferInstance
      exact (Equiv.trans Additive.ofMul (kanPiGenEMEquiv g n j').toEquiv).subsingleton
  · intro r m
    let e := kanPiGenEMEquiv g (r + 2) (m + 1)
    have hfin : Finite (∀ d : ℕ, Fin (g d) → Additive (kanPi (simplicialEM (ZMod 2) (r + 2 + d)) (simplicialEMBase (ZMod 2) (r + 2 + d)) (m + 2))) := by
      let ev := fun f : (∀ d : ℕ, Fin (g d) → Additive (kanPi (simplicialEM (ZMod 2) (r + 2 + d)) (simplicialEMBase (ZMod 2) (r + 2 + d)) (m + 2))) => f (m - r)
      have hinj : Function.Injective ev := fun f₁ f₂ h => funext fun d => funext fun i => by
        by_cases hd : r + 2 + d = m + 2
        · have hdeq : d = m - r := by omega
          subst hdeq; exact congrFun h i
        · exact (kanPi_simplicialEM_subsingleton (ZMod 2) m (r + 2 + d) (Ne.symm hd)).elim _ _
      have : Finite (Additive (kanPi (simplicialEM (ZMod 2) (r + 2 + (m - r))) (simplicialEMBase (ZMod 2) (r + 2 + (m - r))) (m + 2))) := by
        by_cases hrm : r ≤ m
        · have hdeg : r + 2 + (m - r) = m + 2 := by omega
          have e1 := (kanPiSimplicialEMEquiv (ZMod 2) (m + 1) (r + 2 + (m - r))).trans
            ((show RelSimpCohomology (ZMod 2) Δ[m + 2] ∂Δ[m + 2] (r + 2 + (m - r)) ≃+
              RelSimpCohomology (ZMod 2) Δ[m + 2] ∂Δ[m + 2] (m + 2) from by rw [hdeg]).trans
              (relSimpCohomologyTopEquiv (ZMod 2) (m + 2)))
          exact Finite.of_equiv (ZMod 2) e1.symm.toEquiv
        · have := kanPi_simplicialEM_subsingleton (ZMod 2) m (r + 2 + (m - r)) (by omega); infer_instance
      exact Finite.of_injective ev hinj
    exact @AddGroup.fg_of_finite _ _ (Finite.of_equiv _ e.symm.toEquiv)
  · intro r m
    let e1 := kanPiGenEMEquiv g (r + 2) (m + 1); let e2 := kanPiGenEMEquiv g (r + 3) (m + 2)
    have hadd : ∀ d, r + 2 + d + 1 = r + 3 + d := fun d => by omega
    have hcomm : ∀ d (i : Fin (g d)) x, e2 (kanSpectrumLevelStep (genEMKanSpectrum g) (r + 2) m x) d i =
          (kanPiMonoidHom (castEMSimp' (hadd d)) (castEMSimp'_base (hadd d)) (m + 2)).toAdditive
            (kanSpectrumLevelStep (emKanSpectrum (ZMod 2)) (r + 2 + d) m (e1 x d i)) := fun d i x => by
      obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x
      refine Quot.inductionOn a fun s => congrArg Additive.ofMul (congrArg kanPiMk (RelativeMorphism.ext (SSet.yonedaEquiv.injective ?_)))
      have h1 := (SSet.yonedaEquiv_comp _ _).trans (congrArg ((genEMSpaceProj g (r + 3) d i).app (op ⦋m + 3⦌))
        (Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.yonedaEquiv (s.map ≫ genEMLoopMap g (r + 2))).1))
      have h2 := (SSet.yonedaEquiv_comp _ _).trans (congrArg ((castEMSimp' (hadd d)).app (op ⦋m + 3⦌))
        (Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.yonedaEquiv ((s.map ≫ genEMSpaceProj g (r + 2) d i) ≫ emLoopMap (ZMod 2) (r + 2 + d))).1))
      have ha := SSet.yonedaEquiv_comp s.map (genEMLoopMap g (r + 2))
      have hb := SSet.yonedaEquiv_comp (s.map ≫ genEMSpaceProj g (r + 2) d i) (emLoopMap (ZMod 2) (r + 2 + d))
      have hc := SSet.yonedaEquiv_comp s.map (genEMSpaceProj g (r + 2) d i)
      exact h1.trans ((by rw [ha, hb, hc]; rfl : _ = _).trans h2.symm)
    let diag : (∀ d, Fin (g d) → kanPiAddGroup (simplicialEM (ZMod 2) (r + 2 + d)) (simplicialEMBase (ZMod 2) (r + 2 + d)) m) →
        (∀ d, Fin (g d) → kanPiAddGroup (simplicialEM (ZMod 2) (r + 3 + d)) (simplicialEMBase (ZMod 2) (r + 3 + d)) (m + 1)) :=
      fun f d i => (kanPiMonoidHom (castEMSimp' (hadd d)) (castEMSimp'_base (hadd d)) (m + 2)).toAdditive
        (kanSpectrumLevelStep (emKanSpectrum (ZMod 2)) (r + 2 + d) m (f d i))
    have hdiag : Function.Bijective diag :=
      ⟨fun _ _ h => funext fun d => funext fun i => (emKanSpectrum_step_bijective (ZMod 2) (r + 2 + d) m).1
          ((castEMSimp'_pi_bijective (hadd d) (m + 2)).1 (congrFun (congrFun h d) i)),
       fun y => by choose u hu using fun d i => ((castEMSimp'_pi_bijective (hadd d) (m + 2)).comp (emKanSpectrum_step_bijective (ZMod 2) (r + 2 + d) m)).2 (y d i); exact ⟨u, funext fun d => funext fun i => hu d i⟩⟩
    exact (Function.Bijective.of_comp_iff' e2.bijective _).mp
      ((show (e2 : _ → _) ∘ kanSpectrumLevelStep (genEMKanSpectrum g) (r + 2) m = diag ∘ e1 from funext fun x => funext fun d => funext fun i => hcomm d i x) ▸ hdiag.comp e1.bijective)

private lemma five_lemma_add {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type*}
    [AddCommGroup A1] [AddCommGroup A2] [AddCommGroup A3] [AddCommGroup A4] [AddCommGroup A5]
    [AddCommGroup B1] [AddCommGroup B2] [AddCommGroup B3] [AddCommGroup B4] [AddCommGroup B5]
    (f1 : A1 →+ A2) (f2 : A2 →+ A3) (f3 : A3 →+ A4) (f4 : A4 →+ A5)
    (g1 : B1 →+ B2) (g2 : B2 →+ B3) (g3 : B3 →+ B4) (g4 : B4 →+ B5)
    (α1 : A1 →+ B1) (α2 : A2 →+ B2) (α3 : A3 →+ B3) (α4 : A4 →+ B4) (α5 : A5 →+ B5)
    (hc1 : ∀ x, α2 (f1 x) = g1 (α1 x)) (hc2 : ∀ x, α3 (f2 x) = g2 (α2 x))
    (hc3 : ∀ x, α4 (f3 x) = g3 (α3 x)) (hc4 : ∀ x, α5 (f4 x) = g4 (α4 x))
    (hf2 : ∀ x, f2 x = 0 ↔ ∃ u, f1 u = x) (hf3 : ∀ x, f3 x = 0 ↔ ∃ u, f2 u = x) (hf4 : ∀ x, f4 x = 0 ↔ ∃ u, f3 u = x)
    (hg2 : ∀ y, g2 y = 0 ↔ ∃ u, g1 u = y) (hg3 : ∀ y, g3 y = 0 ↔ ∃ u, g2 u = y) (hg4 : ∀ y, g4 y = 0 ↔ ∃ u, g3 u = y)
    (hα1 : Function.Surjective α1) (hα2 : Function.Bijective α2) (hα4 : Function.Bijective α4) (hα5 : Function.Injective α5) :
    Function.Bijective α3 := by
  refine ⟨(injective_iff_map_eq_zero α3).mpr fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨u, rfl⟩ := (hf3 x).mp (hα4.1 (by rw [hc3, hx, map_zero, map_zero]))
    obtain ⟨v, hv⟩ := (hg2 (α2 u)).mp ((hc2 u).symm.trans hx)
    obtain ⟨w, rfl⟩ := hα1 v
    rw [hα2.1 (hv.symm.trans (hc1 w).symm)]; exact (hf2 (f1 w)).mpr ⟨w, rfl⟩
  · obtain ⟨a4, ha4⟩ := hα4.2 (g3 y)
    obtain ⟨a3, rfl⟩ := (hf4 a4).mp (hα5 (by rw [hc4, ha4, (hg4 (g3 y)).mpr ⟨y, rfl⟩, map_zero]))
    obtain ⟨b2, hb2⟩ := (hg3 (y - α3 a3)).mp (by rw [map_sub, ← hc3, ha4, sub_self])
    obtain ⟨a2, rfl⟩ := hα2.2 b2
    exact ⟨a3 + f2 a2, by rw [map_add, hc2, hb2, add_sub_cancel]⟩

private lemma addGroup_fg_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hex : ∀ b, g b = 0 ↔ ∃ a, f a = b) [AddGroup.FG A] [AddGroup.FG C] : AddGroup.FG B := by
  have : Module.Finite ℤ A := (addGroup_fg_iff_module_finite_int A).mp inferInstance
  have : Module.Finite ℤ C := (addGroup_fg_iff_module_finite_int C).mp inferInstance
  let fL : A →ₗ[ℤ] B := f.toIntLinearMap; let gL : B →ₗ[ℤ] C := g.toIntLinearMap
  have hker : LinearMap.ker gL = LinearMap.range fL := by ext b; exact hex b
  have : Module.Finite ℤ (LinearMap.ker gL) := by rw [hker]; exact Module.Finite.range fL
  have : IsNoetherian ℤ C := isNoetherian_of_isNoetherianRing_of_finite ℤ C
  have : Module.Finite ℤ (LinearMap.range gL) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range gL))
  have : Module.Finite ℤ (B ⧸ LinearMap.ker gL) := Module.Finite.equiv gL.quotKerEquivRange.symm
  have : Module.Finite ℤ B := Module.Finite.of_submodule_quotient (LinearMap.ker gL)
  exact (addGroup_fg_iff_module_finite_int B).mpr inferInstance

lemma kanSpectrumHofib_hasInjectiveStructMaps {X Y : KanSpectrum} (f : KanSpectrumMap X Y)
    (hX : HasInjectiveStructMaps X) (hY : HasInjectiveStructMaps Y) :
    HasInjectiveStructMaps (kanSpectrumHofib f) := fun n q z₁ z₂ h => by
  have hx := congrArg (fun w : (kanLoopSpace (kanHofibR (f.level (n + 1)) (Y.base (n + 1))) _).obj q => w.1.1.1) h
  have hp := congrArg (fun w : (kanLoopSpace (kanHofibR (f.level (n + 1)) (Y.base (n + 1))) _).obj q => w.1.1.2.1) h
  exact Subtype.ext (Prod.ext (hX n q (Subtype.ext hx)) (Subtype.ext (hY n (op ⦋q.unop.len + 1⦌) (Subtype.ext hp))))

/-- `shiftSpectrum (kanSpectrumHofib f)` preserves `IsAdamsStage`. -/
theorem shift_hofib_isAdamsStage {X Y : KanSpectrum} (f : KanSpectrumMap X Y)
    (hX : IsAdamsStage X) (hY : IsAdamsStage Y) :
    IsAdamsStage (shiftSpectrum (kanSpectrumHofib f)) := by
  refine ⟨shiftSpectrum_hasInjectiveStructMaps (kanSpectrumHofib_hasInjectiveStructMaps f hX.inj hY.inj),
    by simpa using hasLinearConnectivity_shift_hofib f hX.conn hY.conn, ?_, ?_⟩
  · intro r m
    have : AddGroup.FG (Additive (kanPi (Y.space (r + 3)) (Y.base (r + 3)) (m + 3))) := hY.fg (r + 1) (m + 1)
    have : AddGroup.FG (Additive (kanPi (X.space (r + 3)) (X.base (r + 3)) (m + 2))) := hX.fg (r + 1) m
    exact addGroup_fg_of_exact
      (kanHofibRDelta (f.level (r + 3)) (f.level_base (r + 3)) (m + 1)).toAdditive
      (kanPiMonoidHom (kanHofibRProj (f.level (r + 3)) (Y.base (r + 3))) (x₀ := kanHofibRBase (f.level (r + 3)) (f.level_base (r + 3))) (y₀ := X.base (r + 3)) rfl (m + 1)).toAdditive
      (fun b => kanHofibR_exact_at_hofib (f.level (r + 3)) (f.level_base (r + 3)) (m + 1) (Additive.toMul b))
  · intro r m; let p := kanSpectrumHofibProj f
    exact five_lemma_add (kanSpectrumLevelMap f (r + 3) (m + 1))
      (kanHofibRDelta (f.level (r + 3)) (f.level_base (r + 3)) (m + 1)).toAdditive
      (kanSpectrumLevelMap p (r + 3) m) (kanSpectrumLevelMap f (r + 3) m)
      (kanSpectrumLevelMap f (r + 4) (m + 2))
      (kanHofibRDelta (f.level (r + 4)) (f.level_base (r + 4)) (m + 2)).toAdditive
      (kanSpectrumLevelMap p (r + 4) (m + 1)) (kanSpectrumLevelMap f (r + 4) (m + 1))
      (kanSpectrumLevelStep X (r + 3) (m + 1)) (kanSpectrumLevelStep Y (r + 3) (m + 1))
      (kanSpectrumLevelStep (kanSpectrumHofib f) (r + 3) m) (kanSpectrumLevelStep X (r + 3) m) (kanSpectrumLevelStep Y (r + 3) m)
      (fun x => (kanSpectrumLevelMap_step f (r + 3) (m + 1) x).symm)
      (fun y => congrArg Additive.ofMul (kanHofibRDelta_natural_loop
        (f.level (r + 3)) (f.level_base (r + 3)) (f.level (r + 4)) (f.level_base (r + 4))
        (X.structMap (r + 3)) (X.structMap_base (r + 3)) (Y.structMap (r + 3)) (Y.structMap_base (r + 3))
        (f.comm (r + 3)) (m + 1) (Additive.toMul y)))
      (fun x => (kanSpectrumLevelMap_step p (r + 3) m x).symm) (fun x => (kanSpectrumLevelMap_step f (r + 3) m x).symm)
      (fun y => kanHofibR_exact_at_target (f.level (r + 3)) (f.level_base (r + 3)) (m + 1) (Additive.toMul y))
      (fun x => kanHofibR_exact_at_hofib (f.level (r + 3)) (f.level_base (r + 3)) (m + 1) (Additive.toMul x))
      (fun x => kanHofibR_exact_at_source (f.level (r + 3)) (f.level_base (r + 3)) (m + 1) (Additive.toMul x))
      (fun y => kanHofibR_exact_at_target (f.level (r + 4)) (f.level_base (r + 4)) (m + 2) (Additive.toMul y))
      (fun x => kanHofibR_exact_at_hofib (f.level (r + 4)) (f.level_base (r + 4)) (m + 2) (Additive.toMul x))
      (fun x => kanHofibR_exact_at_source (f.level (r + 4)) (f.level_base (r + 4)) (m + 2) (Additive.toMul x))
      (hX.omega (r + 1) (m + 1)).2 (hY.omega (r + 1) (m + 1)) (hX.omega (r + 1) m) (hY.omega (r + 1) m).1

/-- For any `E` whose `omegaSpectrum E` satisfies `IsAdamsStage`, `H^d(omegaSpectrum E; 𝔽₂)` is finite-dimensional. -/
theorem omegaSpectrum_coh_finite (E : KanSpectrum) (hSt : IsAdamsStage (omegaSpectrum E)) (d : ℕ) :
    Module.Finite (ZMod 2) ((kanSpectrumMod2Cohomology (omegaSpectrum E)).carrier d) := by
  let Q := omegaSpectrum E; let R := d + 5
  have hstep_bij : ∀ r ≥ R, Function.Bijective (seqLoopCohStep Q.space Q.base Q.structMap Q.structMap_base d r) := by
    intro r hr
    let iso : Q.space r ≅ kanLoopSpace (Q.space (r + 1)) (Q.base (r + 1)) :=
      NatIso.ofComponents (fun q => Equiv.toIso (Equiv.ofBijective ((Q.structMap r).app q) (omegaSpectrum_structMap_bijective E r q)))
        fun φ => by ext x; exact ConcreteCategory.congr_hom ((Q.structMap r).naturality φ) x
    have hinv_b : iso.inv.app (op ⦋0⦌) (kanLoopBase (Q.space (r + 1)) (Q.base (r + 1))) = Q.base r := by
      apply (omegaSpectrum_structMap_bijective E r (op ⦋0⦌)).1
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app iso.inv_hom_id (op ⦋0⦌)) _).trans (Q.structMap_base r).symm
    have hst : Function.Bijective (reducedCohomologyMap (Q.structMap r) (Q.structMap_base r) (d + r)) :=
      ⟨fun a b h => by
        have h1 : ∀ u, reducedCohomologyMap iso.inv hinv_b (d + r)
            (reducedCohomologyMap (Q.structMap r) (Q.structMap_base r) (d + r) u) = u := fun u =>
          Submodule.Quotient.induction_on _ u fun α => congrArg (reducedCohomologyMk _ _ _) (Subtype.ext (funext fun σ =>
            congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app iso.inv_hom_id (op ⦋d + r⦌)) σ)))
        rw [← h1 a, ← h1 b, h],
       fun y => ⟨reducedCohomologyMap iso.inv hinv_b (d + r) y,
        Submodule.Quotient.induction_on _ y fun α => congrArg (reducedCohomologyMk _ _ _) (Subtype.ext (funext fun σ =>
          congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋d + r⦌)) σ)))⟩⟩
    exact hst.comp ((loopCohomologyMap_bijective (Q.base (r + 1)) (k := r + 1) (m := d + r) (by omega)
      (fun j hj => hSt.conn (r + 1) j (by omega)) (by omega) (by omega)).comp
      (gradCast (M := ReducedCohomology (Q.space (r + 1)) (Q.base (r + 1))) (show d + (r + 1) = d + r + 1 by omega)).bijective)
  have heval_inj : Function.Injective (fun u : (kanSpectrumMod2Cohomology Q).carrier d => u.1 R) := fun u v huv => by
    have hge : ∀ r ≥ R, u.1 r = v.1 r := fun r hr => by
      obtain ⟨k, rfl⟩ : ∃ k, r = R + k := ⟨r - R, by omega⟩
      induction k with
      | zero => exact huv
      | succ k ih => exact (hstep_bij (R + k) (by omega)).1 ((u.2 (R + k)).trans ((ih (by omega)).trans (v.2 (R + k)).symm))
    exact Subtype.ext (funext (compat_eq_of_ge (seqLoopCohStep Q.space Q.base Q.structMap Q.structMap_base d)
      (fun n => u.2 n) (fun n => v.2 n) R hge))
  have : Module.Finite (ZMod 2) (ReducedCohomology (Q.space R) (Q.base R) (d + R)) := hSt.levelCohFinite (d + 3) (d + R) (by dsimp only [R]; omega)
  have : Finite (ReducedCohomology (Q.space R) (Q.base R) (d + R)) := finite_of_module_finite_zmod2
  have : Finite ((kanSpectrumMod2Cohomology Q).carrier d) := Finite.of_injective _ heval_inj
  exact module_finite_of_finite_zmod2

/-- **Finite-Type Spectrum Cohomology:** for every connective finite-type topological spectrum `E`,
`(spectrumMod2Cohomology E).carrier d` is finite-dimensional over `𝔽₂` in every degree `d : ℕ`. -/
theorem spectrumMod2Cohomology_finiteType (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (d : ℕ) :
    Module.Finite (ZMod 2) ((spectrumMod2Cohomology E).carrier d) := by
  let M := monoKanSpectrum (singSpectrum E)
  have : Module.Finite (ZMod 2) ((kanSpectrumMod2Cohomology (omegaSpectrum M)).carrier d) :=
    omegaSpectrum_coh_finite M (omegaMonoSing_isAdamsStage E hConn hFin) d
  have : Finite ((kanSpectrumMod2Cohomology (omegaSpectrum M)).carrier d) := finite_of_module_finite_zmod2
  have : Finite ((kanSpectrumMod2Cohomology M).carrier d) :=
    Finite.of_surjective _ (omegaSpectrumIncl_coh_bijective M (monoKanSpectrum_hasInjectiveStructMaps _) d).2
  have : Finite ((spectrumMod2Cohomology E).carrier d) :=
    Finite.of_injective _ (monoKanSpectrumProj_coh_bijective (singSpectrum E) d).1
  exact module_finite_of_finite_zmod2

/-- Concrete sanity check: `hF2KanSpectrum` satisfies `IsAdamsStage` and has finite-dimensional
mod-2 reduced cohomology in degree `2` at level `2`. -/
theorem postnikovFiniteCohomology_sanity :
    IsAdamsStage hF2KanSpectrum ∧
    Module.Finite (ZMod 2) (ReducedCohomology (hF2KanSpectrum.space 2) (hF2KanSpectrum.base 2) 2) :=
  ⟨genEM_isAdamsStage _, (genEM_isAdamsStage _).levelCohFinite 0 2 (by omega)⟩

end AdamsStageAndFiniteType

end SymmetryPhysics.Topology.GeometricBordism.PostnikovFiniteCohomology
