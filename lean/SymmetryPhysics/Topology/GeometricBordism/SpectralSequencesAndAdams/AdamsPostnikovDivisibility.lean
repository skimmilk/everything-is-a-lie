/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.PostnikovFiniteCohomology
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumCohomologyLES
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.ExactCoupleTwoTorsion

/-!
# Postnikov 2-Divisibility and Mod-2 Cohomology Vanishing Primitives

Space-level simplicial homotopy and mod-2 cohomology primitives for Adams convergence:

1. `cohomology_bijective_of_kanPi_bijective`: weak equivalences between `(m - 1)`-connected Kan
   complexes induce mod-2 cohomology isomorphisms in the stable range `1 ≤ q < 2 * m - 1`.
2. `emTwoMul_cohomology_zero`: multiplication by `2` on `K(G, m)` (`m ≥ 2`) induces `0` on
   `H^q(K(G, m); 𝔽₂)` for `1 ≤ q < 2 * m`.
3. `exists_two_factor_of_fg`: Noetherian 2-factorization for homomorphisms into f.g. abelian groups.
4. `postnikovFiber_coh_zero_of_two_factor` & `postnikovStage_coh_zero_step`: inductive vanishing
   of Postnikov-stage mod-2 cohomology maps under `× 2`-factoring homotopy maps.
5. `exists_two_smul_of_hom_zmod2_zero`: mod-2 dual divisibility criterion in abelian groups.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop KanLoop KanLoopPi
  Mod2CapProduct NormalizedCochains TransgressionSS SimplicialSerre SerreE2Edge SerreExact
  SingleGroupKan SimplicialPostnikov KanSpectrumHofib KanSpectra KanSpectrumEM
  ReducedSSetCohomology SpectrumCohomology Mod2Whitehead KanSpectrumCohomologyLES
  PostnikovFiniteCohomology

namespace SymmetryPhysics.Topology.GeometricBordism.AdamsPostnikovDivisibility

/-! ### 1. Weak-Equivalence Cohomology Isomorphism in the Stable Range -/

section WeakEquivCohomology

private lemma kanPi_subsingleton_of_iso' {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (e : X ≅ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hxy : e.hom.app (op ⦋0⦌) x₀ = y₀)
    {n : ℕ} (hY : Subsingleton (kanPi Y y₀ n)) : Subsingleton (kanPi X x₀ n) := ⟨fun a b => by
  have hyx : e.inv.app (op ⦋0⦌) y₀ = x₀ := by
    rw [← hxy]; exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x₀
  have h1 := congrArg (kanPiMap e.inv hyx n) (hY.elim (kanPiMap e.hom hxy n a) (kanPiMap e.hom hxy n b))
  rw [← kanPiMap_comp, ← kanPiMap_comp] at h1
  have h2 : kanPiMap (𝟙 X) rfl n a = kanPiMap (𝟙 X) rfl n b := by simpa [e.hom_inv_id] using h1
  rwa [kanPiMap_id, kanPiMap_id] at h2⟩

private def cohomologyIsoEquiv {X Y : SSet.{0}} (e : X ≅ Y) (q : ℕ) :
    Mod2CapProduct.Cohomology Y q ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology X q :=
  LinearEquiv.ofBijective (Mod2CapProduct.cohomologyMap e.hom q)
    ⟨fun a b h => by
      have h1 : ∀ u, Mod2CapProduct.cohomologyMap e.inv q (Mod2CapProduct.cohomologyMap e.hom q u) = u := fun u =>
        Submodule.Quotient.induction_on _ u fun α => congrArg (cohomologyMk Y q) (Subtype.ext (funext fun σ =>
          congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋q⦌)) σ)))
      rw [← h1 a, ← h1 b, h],
     fun y => ⟨Mod2CapProduct.cohomologyMap e.inv q y,
      Submodule.Quotient.induction_on _ y fun α => congrArg (cohomologyMk X q) (Subtype.ext (funext fun σ =>
        congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋q⦌)) σ)))⟩⟩

/-- A pointed map between `(m - 1)`-connected Kan complexes (`m ≥ 2`) inducing bijections on all
`kanPi` induces bijections on `Mod2CapProduct.Cohomology _ q` for `1 ≤ q < 2 * m - 1`. -/
theorem cohomology_bijective_of_kanPi_bijective {A B : SSet.{0}} [KanComplex A] [KanComplex B]
    (g : A ⟶ B) {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌} (hg : g.app (op ⦋0⦌) a₀ = b₀)
    {m q : ℕ} (hm : 2 ≤ m) (hA : ∀ j < m, Subsingleton (kanPi A a₀ j))
    (hB : ∀ j < m, Subsingleton (kanPi B b₀ j)) (hpi : ∀ j, Function.Bijective (kanPiMap g hg j))
    (hq1 : 1 ≤ q) (hqm : q < 2 * m - 1) :
    Function.Bijective (Mod2CapProduct.cohomologyMap g q) := by
  cases q with
  | zero => omega
  | succ q' =>
    cases q' with
    | zero =>
      have h1 : Subsingleton (Mod2CapProduct.Cohomology A 1) :=
        (simpCohomologyZMod2Equiv A 1).toEquiv.subsingleton_congr.mp
          (hurewicz_cohomology_vanish (ZMod 2) a₀ (by omega) (by omega) hA)
      have h2 : Subsingleton (Mod2CapProduct.Cohomology B 1) :=
        (simpCohomologyZMod2Equiv B 1).toEquiv.subsingleton_congr.mp
          (hurewicz_cohomology_vanish (ZMod 2) b₀ (by omega) (by omega) hB)
      exact ⟨fun _ _ _ => h2.elim _ _, fun y => ⟨0, h1.elim _ y⟩⟩
    | succ q'' =>
      let q1 := q'' + 1
      have hHpi : ∀ j, Subsingleton (kanPi (kanHofibR g b₀) (kanHofibRBase g hg) j) := fun j => by
        cases j with
        | zero => exact kanHofibR_connected g hg (hA 0 (by omega)) (kanLoopSpaceR_connected b₀ (hB 1 (by omega)))
        | succ j' =>
          have hconst : ∀ x : kanPi (kanHofibR g b₀) (kanHofibRBase g hg) (j' + 1), x = 1 := fun x => by
            have hp : kanPiMonoidHom (kanHofibRProj g b₀) (x₀ := kanHofibRBase g hg) (y₀ := a₀) rfl j' x = 1 := by
              have h0 : kanPiMonoidHom g hg j' (kanPiMonoidHom (kanHofibRProj g b₀) (x₀ := kanHofibRBase g hg) (y₀ := a₀) rfl j' x) = 1 :=
                (kanHofibR_exact_at_source g hg j' _).mpr ⟨x, rfl⟩
              exact (hpi (j' + 1)).1 (h0.trans (map_one (kanPiMonoidHom g hg j')).symm)
            obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib g hg j' x).mp hp
            obtain ⟨z, hz⟩ := (hpi (j' + 2)).2 y
            exact (kanHofibR_exact_at_target g hg j' y).mpr ⟨z, hz⟩
          exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
      have hHcoh : ∀ r, 0 < r → Subsingleton (Mod2CapProduct.Cohomology (kanHofibR g b₀) r) := fun r hr =>
        (simpCohomologyZMod2Equiv _ r).toEquiv.subsingleton_congr.mp
          (hurewicz_cohomology_vanish (ZMod 2) (kanHofibRBase g hg) hr (Nat.lt_succ_self r) (fun j _ => hHpi j))
      have hLpi : ∀ j < m - 1, Subsingleton (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) j) := fun j hj => by
        cases j with
        | zero => exact kanLoopSpaceR_connected b₀ (hB 1 (by omega))
        | succ j' => exact (kanLoopRPiMulEquiv B b₀ j').toEquiv.subsingleton_congr.mpr (hB (j' + 2) (by omega))
      have hLcoh : ∀ r, 0 < r → r < m - 1 → Subsingleton (Mod2CapProduct.Cohomology (kanLoopSpaceR B b₀) r) := fun r hr0 hrm =>
        (simpCohomologyZMod2Equiv _ r).toEquiv.subsingleton_congr.mp
          (hurewicz_cohomology_vanish (ZMod 2) (kanLoopRBase B b₀) hr0 hrm hLpi)
      let p := kanHofibRProj g b₀; let iso := kanLoopRIsoHofibRFiber g hg
      let f₀ : (kanFiber p a₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase B b₀)
      have hF0 : Subsingleton (kanPi (kanFiber p a₀) f₀ 0) :=
        kanPi_subsingleton_of_iso' iso.symm (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _) (hLpi 0 (by omega))
      have hFcoh : ∀ r, 0 < r → r < m - 1 → Subsingleton (Mod2CapProduct.Cohomology (kanFiber p a₀ : SSet.{0}) r) := fun r hr0 hrm =>
        (cohomologyIsoEquiv iso r).toEquiv.subsingleton_congr.mpr (hLcoh r hr0 hrm)
      let τH := serreTransgression p a₀ hm hA f₀ hF0 hFcoh (k := q1) (by omega) (by omega)
      have hτ_bij : Function.Bijective τH := by
        refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_), fun y => ?_⟩
        · rw [← serre_exact_at_fiber p a₀ hm hA f₀ hF0 hFcoh (k := q1) (by omega) (by omega)] at hu
          rcases hu with ⟨w, rfl⟩; rw [(hHcoh q1 (by omega)).elim w 0, map_zero]; exact Submodule.zero_mem _
        · have hy : y ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap p (q1 + 1)) := by
            rw [LinearMap.mem_ker]; exact (hHcoh (q1 + 1) (by omega)).elim _ 0
          rw [serre_exact_at_base p a₀ hm hA f₀ hF0 hFcoh (k := q1) (by omega) (by omega)] at hy; exact hy
      have hnat : ∀ y : ReducedCohomology B b₀ (q1 + 1),
          τH (Mod2CapProduct.cohomologyMap iso.inv q1 (reducedToMod2 _ _ q1 (loopCohomologyMapR B b₀ q1 y))) =
            Mod2CapProduct.cohomologyMap g (q1 + 1) (reducedToMod2 B b₀ (q1 + 1) y) := fun y => by
        have htr := isTransgression_natural (p₁ := p) (p₂ := kanPathProjR B b₀)
          (ssetPullbackSnd g (kanPathProjR B b₀)) g (by ext _ z; exact z.2.symm) hg iso.inv rfl
          (loopCohomologyMapR_isTransgression B b₀ q1 y)
        exact (serreTransgression_unique p a₀ hm hA f₀ hF0 hFcoh (k := q1) (by omega) (by omega) htr).symm
      have hLbij := (hτ_bij.comp ((cohomologyIsoEquiv iso.symm q1).bijective.comp
        ((reducedToMod2_bijective_of_pos _ _ (by omega)).comp
          (loopCohomologyMapR_bijective b₀ hm hB (by omega) (by omega)))))
      have hRbij := reducedToMod2_bijective_of_pos B b₀ (show 1 ≤ q1 + 1 by omega)
      exact (Function.Bijective.of_comp_iff (Mod2CapProduct.cohomologyMap g (q1 + 1)) hRbij).mp
        ((funext hnat : (fun y => τH (Mod2CapProduct.cohomologyMap iso.inv q1 (reducedToMod2 _ _ q1 (loopCohomologyMapR B b₀ q1 y)))) =
          Mod2CapProduct.cohomologyMap g (q1 + 1) ∘ reducedToMod2 B b₀ (q1 + 1)) ▸ hLbij)

end WeakEquivCohomology

/-! ### 2. Multiplication by `2` on `K(G, m)` Induces Zero on Stable Mod-2 Cohomology -/

section EMTwoMul

/-- Functorial morphism `K(G₁, m) ⟶ K(G₂, m)` induced by an additive homomorphism `φ : G₁ →+ G₂`. -/
def emAddHomMap {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (φ : G₁ →+ G₂) (m : ℕ) :
    simplicialEM G₁ m ⟶ simplicialEM G₂ m where
  app q := TypeCat.ofHom fun α =>
    ⟨fun σ => φ (α.1 σ), funext fun τ => by
      change (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • φ (α.1 ((Δ[q.unop.len] : SSet.{0}).δ i τ))) = 0
      have h0 : (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • α.1 ((Δ[q.unop.len] : SSet.{0}).δ i τ)) = 0 := congrFun α.2 τ
      calc (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • φ (α.1 ((Δ[q.unop.len] : SSet.{0}).δ i τ)))
          = φ (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • α.1 ((Δ[q.unop.len] : SSet.{0}).δ i τ)) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_zsmul φ _ _).symm
        _ = 0 := by rw [h0, map_zero]⟩
  naturality _ _ _ := rfl

lemma emAddHomMap_base {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (φ : G₁ →+ G₂) (m : ℕ) :
    (emAddHomMap φ m).app (op ⦋0⦌) (simplicialEMBase G₁ m) = simplicialEMBase G₂ m :=
  Subtype.ext (funext fun _ => map_zero φ)

private lemma cohomologyMap_const_zero {X Y : SSet.{0}} (y₀ : Y _⦋0⦌) {q : ℕ} (hq : 1 ≤ q) :
    Mod2CapProduct.cohomologyMap (SSet.const y₀ : X ⟶ Y) q = 0 := by
  apply LinearMap.ext; intro u
  obtain ⟨u', rfl⟩ := (reducedToMod2_bijective_of_pos Y y₀ hq).2 u
  refine Submodule.Quotient.induction_on _ u' fun α => ?_
  have h0 : (⟨fun σ => α.1 ((SSet.const y₀ : X ⟶ Y).app (op ⦋q⦌) σ), by
      change Mod2CapProduct.coboundary X q _ = 0; funext τ
      change ∑ i : Fin (q + 2), α.1 ((SSet.const y₀ : X ⟶ Y).app (op ⦋q⦌) (X.δ i τ)) = 0
      exact Finset.sum_eq_zero fun i _ => by rw [const_app_eq]; exact α.2.1⟩ : Mod2CapProduct.cocycles X q) = 0 :=
    Subtype.ext (funext fun σ => by change α.1 _ = 0; rw [const_app_eq]; exact α.2.1)
  change cohomologyMk X q ⟨fun σ => α.1 ((SSet.const y₀ : X ⟶ Y).app (op ⦋q⦌) σ), _⟩ = 0
  rw [h0, map_zero]

/-- **Universal `× 2` mod-2 cohomology vanishing on `K(G, m)`:** for every abelian group `G`,
`m ≥ 2`, and `1 ≤ q < 2 * m`, `(emAddHomMap (2 • id) m)^* = 0` on `H^q(K(G, m); 𝔽₂)`. -/
theorem emTwoMul_cohomology_zero (G : Type) [AddCommGroup G] {m q : ℕ} (hm : 2 ≤ m)
    (hq1 : 1 ≤ q) (hqm : q < 2 * m) :
    Mod2CapProduct.cohomologyMap (emAddHomMap ((2 : ℤ) • AddMonoidHom.id G) m) q = 0 := by
  let K := simplicialEM G m; let k₀ := simplicialEMBase G m
  let μ : K ⊗ K ⟶ K :=
    { app := fun _ => TypeCat.ofHom fun p =>
        ⟨fun σ => p.1.1 σ + p.2.1 σ, funext fun τ => by
          have h1 : (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • p.1.1 _) = 0 := congrFun p.1.2 τ
          have h2 : (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • p.2.1 _) = 0 := congrFun p.2.2 τ
          change (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • (p.1.1 _ + p.2.1 _)) = 0
          simp_rw [smul_add, Finset.sum_add_distrib, h1, h2, add_zero]⟩
      naturality := fun _ _ _ => rfl }
  let Δ : K ⟶ K ⊗ K := lift (𝟙 K) (𝟙 K)
  let i₁ : K ⟶ K ⊗ K := lift (𝟙 K) (SSet.const k₀)
  let i₂ : K ⟶ K ⊗ K := lift (SSet.const k₀) (𝟙 K)
  have hfac : emAddHomMap ((2 : ℤ) • AddMonoidHom.id G) m = Δ ≫ μ := by
    ext q α; apply Subtype.ext; funext σ; change (2 : ℤ) • α.1 σ = α.1 σ + α.1 σ; exact two_zsmul _
  have hμ1 : i₁ ≫ μ = 𝟙 K := by
    ext q α; apply Subtype.ext; funext σ
    change α.1 σ + ((SSet.const k₀ : K ⟶ K).app q α).1 σ = α.1 σ; rw [const_app_eq]; exact add_zero _
  have hμ2 : i₂ ≫ μ = 𝟙 K := by
    ext q α; apply Subtype.ext; funext σ
    change ((SSet.const k₀ : K ⟶ K).app q α).1 σ + α.1 σ = α.1 σ; rw [const_app_eq]; exact zero_add _
  have hfib_fst : Fibration (fst K K) := by
    rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨r, ⟨j⟩⟩ := h
    refine ⟨fun {u v} huv => ?_⟩
    obtain ⟨w, hw⟩ := KanComplex.hornFilling (S := K) (u ≫ snd K K)
    refine ⟨⟨⟨lift v w, ?_, by simp⟩⟩⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]; exact huv.w.symm
    · rw [Category.assoc, lift_snd]; exact hw.symm
  let isoF : K ≅ (kanFiber (fst K K) k₀ : SSet.{0}) :=
    { hom :=
        { app := fun q => TypeCat.ofHom fun α => ⟨(KanLoop.constSimplex K k₀ q.unop, α),
            (kanFiber_mem_iff (fst K K) k₀ _).mpr rfl⟩
          naturality := fun _ _ φ => by ext α; apply Subtype.ext; exact Prod.ext (constSimplex_map K k₀ φ.unop).symm rfl }
      inv := { app := fun _ => TypeCat.ofHom fun z => z.1.2, naturality := fun _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := by
        ext q z; apply Subtype.ext; exact Prod.ext ((kanFiber_mem_iff (fst K K) k₀ _).mp z.2).symm rfl }
  have hi2_fac : i₂ = isoF.hom ≫ (kanFiber (fst K K) k₀).ι := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]; ext q α; exact const_app_eq K K k₀ q.unop α
    · rw [lift_snd]; rfl
  have hKconn : ∀ j < m, Subsingleton (kanPi K k₀ j) := fun _ hj => kanPi_simplicialEM_ne G (by omega)
  let f₀ : (kanFiber (fst K K) k₀ : SSet.{0}) _⦋0⦌ := isoF.hom.app (op ⦋0⦌) k₀
  have hF0 : Subsingleton (kanPi (kanFiber (fst K K) k₀) f₀ 0) :=
    kanPi_subsingleton_of_iso' isoF.symm rfl (hKconn 0 (by omega))
  have hFcoh : ∀ r, 0 < r → r < m → Subsingleton (Mod2CapProduct.Cohomology (kanFiber (fst K K) k₀ : SSet.{0}) r) :=
    fun r hr0 hrm => (cohomologyIsoEquiv isoF r).toEquiv.subsingleton_congr.mpr
      ((simpCohomologyZMod2Equiv K r).toEquiv.subsingleton_congr.mp (hurewicz_cohomology_vanish (ZMod 2) k₀ hr0 hrm hKconn))
  have hex := serre_exact_at_total (fst K K) k₀ hm hKconn f₀ hF0 hFcoh (k := q) hq1 (by omega)
  have hcomp_coh : ∀ {A B C : SSet.{0}} (a : A ⟶ B) (b : B ⟶ C) (z : Mod2CapProduct.Cohomology C q),
      Mod2CapProduct.cohomologyMap (a ≫ b) q z = Mod2CapProduct.cohomologyMap a q (Mod2CapProduct.cohomologyMap b q z) :=
    fun {A B C} a b z => Submodule.Quotient.induction_on _ z fun _ => rfl
  have hid_coh : ∀ {A : SSet.{0}} (z : Mod2CapProduct.Cohomology A q), Mod2CapProduct.cohomologyMap (𝟙 A) q z = z :=
    fun z => Submodule.Quotient.induction_on _ z fun _ => rfl
  apply LinearMap.ext; intro u
  let w : Mod2CapProduct.Cohomology (K ⊗ K) q :=
    Mod2CapProduct.cohomologyMap μ q u - Mod2CapProduct.cohomologyMap (fst K K) q u - Mod2CapProduct.cohomologyMap (snd K K) q u
  have hi2w : Mod2CapProduct.cohomologyMap i₂ q w = 0 := by
    dsimp only [w]; rw [map_sub, map_sub, ← hcomp_coh, ← hcomp_coh, ← hcomp_coh, hμ2, lift_fst, lift_snd,
      hid_coh, cohomologyMap_const_zero k₀ hq1, LinearMap.zero_apply, sub_zero, sub_self]
  have hker : w ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (kanFiber (fst K K) k₀).ι q) := by
    rw [LinearMap.mem_ker]; apply (cohomologyIsoEquiv isoF q).injective
    rw [map_zero]; change Mod2CapProduct.cohomologyMap isoF.hom q (Mod2CapProduct.cohomologyMap (kanFiber (fst K K) k₀).ι q w) = 0
    rw [← hcomp_coh, ← hi2_fac]; exact hi2w
  change w ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (fiberSubcomplex (fst K K) k₀).ι q) at hker
  rw [← hex] at hker; rcases hker with ⟨v, hv⟩
  have hv0 : v = 0 := by
    have hi1w : Mod2CapProduct.cohomologyMap i₁ q w = 0 := by
      dsimp only [w]; rw [map_sub, map_sub, ← hcomp_coh, ← hcomp_coh, ← hcomp_coh, hμ1, lift_fst, lift_snd,
        hid_coh, cohomologyMap_const_zero k₀ hq1, LinearMap.zero_apply, sub_self, sub_zero]
    rw [← hv, ← hcomp_coh, lift_fst, hid_coh] at hi1w; exact hi1w
  have hw0 : w = 0 := by rw [← hv, hv0, map_zero]
  have hμu : Mod2CapProduct.cohomologyMap μ q u =
      Mod2CapProduct.cohomologyMap (fst K K) q u + Mod2CapProduct.cohomologyMap (snd K K) q u := by
    have h1 := sub_eq_zero.mp hw0; rw [sub_eq_iff_eq_add] at h1; exact h1.trans (add_comm _ _)
  rw [hfac, hcomp_coh, hμu, map_add, ← hcomp_coh, ← hcomp_coh, lift_fst, lift_snd, hid_coh]
  calc u + u = (1 : ZMod 2) • u + (1 : ZMod 2) • u := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • u := (add_smul _ _ _).symm
    _ = (0 : ZMod 2) • u := by rfl
    _ = 0 := zero_smul _ _

end EMTwoMul

/-! ### 3. Noetherian 2-Factorization and Postnikov Fiber `× 2` Vanishing -/

section PostnikovFactorization

/-- In any finitely generated abelian group `B`, there is an exponent `e` such that every
homomorphism `φ : A →+ B` landing in `2^{e+1} • B` factors as `2 • ψ` for some `ψ : A →+ B`. -/
theorem exists_two_factor_of_fg (B : Type) [AddCommGroup B] [AddGroup.FG B] :
    ∃ e : ℕ, ∀ {A : Type} [AddCommGroup A] (φ : A →+ B),
      (∀ a : A, ∃ b : B, (2 ^ (e + 1) : ℤ) • b = φ a) →
      ∃ ψ : A →+ B, ∀ a : A, (2 : ℤ) • ψ a = φ a := by
  have hfin : Module.Finite ℤ B := by
    obtain ⟨S, hS, hSfin⟩ := (AddGroup.fg_iff (G := B)).mp ‹AddGroup.FG B›
    refine Module.finite_def.mpr ⟨hSfin.toFinset, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x ∈ AddSubgroup.closure (hSfin.toFinset : Set B) := by
      rw [Set.Finite.coe_toFinset, hS]; exact AddSubgroup.mem_top x
    exact (AddSubgroup.closure_le (K := (Submodule.span ℤ (hSfin.toFinset : Set B)).toAddSubgroup)).mpr
      Submodule.subset_span hx
  have hnoeth : IsNoetherian ℤ B := isNoetherian_of_isNoetherianRing_of_finite ℤ B
  let K : ℕ →o Submodule ℤ B :=
    { toFun := fun r => LinearMap.ker ((2 ^ r : ℤ) • (LinearMap.id : B →ₗ[ℤ] B))
      monotone' := fun r₁ r₂ h x hx => by
        change (2 ^ r₁ : ℤ) • x = 0 at hx; change (2 ^ r₂ : ℤ) • x = 0
        rw [← Nat.add_sub_of_le h, pow_add, mul_comm, mul_smul, hx, smul_zero] }
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth K
  refine ⟨e, fun {A} _ φ hdiv => ?_⟩
  choose lift hlift using hdiv
  refine ⟨{ toFun := fun a => (2 ^ e : ℤ) • lift a
            map_zero' := by
              have hmem : lift 0 ∈ K (e + 1) := by change (2 ^ (e + 1) : ℤ) • lift 0 = 0; rw [hlift 0, map_zero]
              rw [← he (e + 1) (Nat.le_succ e)] at hmem; exact hmem
            map_add' := fun a₁ a₂ => by
              have hmem : lift (a₁ + a₂) - (lift a₁ + lift a₂) ∈ K (e + 1) := by
                change (2 ^ (e + 1) : ℤ) • (lift (a₁ + a₂) - (lift a₁ + lift a₂)) = 0
                rw [smul_sub, smul_add, hlift (a₁ + a₂), hlift a₁, hlift a₂, map_add, sub_self]
              rw [← he (e + 1) (Nat.le_succ e)] at hmem
              have h0 : (2 ^ e : ℤ) • (lift (a₁ + a₂) - (lift a₁ + lift a₂)) = 0 := hmem
              rw [smul_sub, smul_add, sub_eq_zero] at h0; exact h0 }, fun a => by
    change (2 : ℤ) • ((2 ^ e : ℤ) • lift a) = φ a; rw [smul_smul, ← pow_succ', hlift a]⟩

/-- Two pointed maps `h₁, h₂ : K(G₁, n + 2) ⟶ K(G₂, n + 2)` inducing the same map on `π_{n+2}`
are simplicially homotopic and hence induce the same map on `Mod2CapProduct.Cohomology`. -/
lemma em_cohomologyMap_eq_of_kanPi_eq {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (n : ℕ)
    (h₁ h₂ : simplicialEM G₁ (n + 2) ⟶ simplicialEM G₂ (n + 2))
    (hh₁ : h₁.app (op ⦋0⦌) (simplicialEMBase G₁ (n + 2)) = simplicialEMBase G₂ (n + 2))
    (hh₂ : h₂.app (op ⦋0⦌) (simplicialEMBase G₁ (n + 2)) = simplicialEMBase G₂ (n + 2))
    (hpi : kanPiMap h₁ hh₁ (n + 2) = kanPiMap h₂ hh₂ (n + 2)) (q : ℕ) :
    Mod2CapProduct.cohomologyMap h₁ q = Mod2CapProduct.cohomologyMap h₂ q := by
  let K₁ := simplicialEM G₁ (n + 2); let k₁ := simplicialEMBase G₁ (n + 2)
  let K₂ := simplicialEM G₂ (n + 2); let k₂ := simplicialEMBase G₂ (n + 2)
  have hconn₁ : ∀ k < n + 2, Subsingleton (kanPi K₁ k₁ k) := fun _ hk => kanPi_simplicialEM_ne G₁ (by omega)
  have hhtpy : Nonempty (SSet.Homotopy h₁ h₂) := by
    rw [simplicialHomotopic_simplicialEM_iff]
    have hcoh : simpCohomologyMk G₂ K₁ (n + 2) (simplicialEMHomEquivCocycles G₂ K₁ (n + 2) h₁) =
        simpCohomologyMk G₂ K₁ (n + 2) (simplicialEMHomEquivCocycles G₂ K₁ (n + 2) h₂) := by
      apply (hurewicz_cohomology_equiv G₂ k₁ (n + 1) hconn₁).injective
      apply AddMonoidHom.ext; intro x
      let E := eilenbergSub K₁ k₁ (n + 1 + 1)
      let isoE := eilenbergSub_kanPiMulEquiv k₁ (n + 1 + 1) (n + 1) hconn₁
      obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x
      obtain ⟨b, rfl⟩ := isoE.surjective a
      refine Quot.inductionOn b fun s => ?_
      have heval : ∀ (h : K₁ ⟶ K₂) (hh : h.app (op ⦋0⦌) k₁ = k₂),
          (hurewicz_cohomology_equiv G₂ k₁ (n + 1) hconn₁)
            (simpCohomologyMk G₂ K₁ (n + 2) (simplicialEMHomEquivCocycles G₂ K₁ (n + 2) h))
            (Additive.ofMul (isoE (kanPiMk s))) =
          relSimpCohomologyTopEquiv G₂ (n + 2) (simplicialEM_relRepresentability G₂ Δ[n + 2] ∂Δ[n + 2] (n + 2)
            (kanPiMap h hh (n + 2) (kanPiMk (ptSimplexMap E.ι rfl s)))) := fun h hh => by
        have hconst0 : (simplicialEMHomEquivCocycles G₂ K₁ (n + 2) h).1 (constSimplex k₁ (n + 2)) = 0 := by
          have hn := ConcreteCategory.congr_hom (h.naturality (⦋n + 2⦌.const ⦋0⦌ 0).op) k₁
          change h.app (op ⦋n + 2⦌) (K₁.map (⦋n + 2⦌.const ⦋0⦌ 0).op k₁) =
            K₂.map (⦋n + 2⦌.const ⦋0⦌ 0).op (h.app (op ⦋0⦌) k₁) at hn
          change (h.app (op ⦋n + 2⦌) (K₁.map (⦋n + 2⦌.const ⦋0⦌ 0).op k₁)).1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) = 0
          rw [hn, hh]; rfl
        have hsymm : (eilenbergSub_kanPiMulEquiv k₁ (n + 1 + 1) (n + 1) hconn₁).symm (isoE (kanPiMk s)) = kanPiMk s :=
          isoE.symm_apply_apply (kanPiMk s)
        dsimp only [hurewicz_cohomology_equiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
          AddMonoidHom.comp_apply]
        erw [hsymm]
        change (simplicialEMHomEquivCocycles G₂ K₁ (n + 2) h).1 (E.ι.app (op ⦋n + 2⦌) (SSet.yonedaEquiv s.map)) -
            (simplicialEMHomEquivCocycles G₂ K₁ (n + 2) h).1 (constSimplex k₁ (n + 2)) = _
        rw [hconst0, sub_zero]; rfl
      change (hurewicz_cohomology_equiv G₂ k₁ (n + 1) hconn₁)
          (simpCohomologyMk G₂ K₁ (n + 2) (simplicialEMHomEquivCocycles G₂ K₁ (n + 2) h₁))
          (Additive.ofMul (isoE (kanPiMk s))) =
        (hurewicz_cohomology_equiv G₂ k₁ (n + 1) hconn₁)
          (simpCohomologyMk G₂ K₁ (n + 2) (simplicialEMHomEquivCocycles G₂ K₁ (n + 2) h₂))
          (Additive.ofMul (isoE (kanPiMk s)))
      rw [heval h₁ hh₁, heval h₂ hh₂, hpi]
    have hcoh' := hcoh.symm
    rw [← sub_eq_zero, ← map_sub] at hcoh'
    exact (QuotientAddGroup.eq_zero_iff _).mp hcoh'
  obtain ⟨H⟩ := hhtpy
  apply LinearMap.ext; intro u
  refine Submodule.Quotient.induction_on _ u fun α => ?_
  apply (simpCohomologyZMod2Equiv K₁ q).symm.injective
  exact DFunLike.congr_fun (cohomologyMap_eq_of_homotopy (ZMod 2) H.h H.h₀ H.h₁ q)
    ((simpCohomologyZMod2Equiv K₂ q).symm (cohomologyMk K₂ q α))

/-- Functorial map on `n`-th Postnikov stages induced by `f : Y ⟶ X`. -/
def postnikovMap {Y X : SSet.{0}} (f : Y ⟶ X) (n : ℕ) :
    postnikovStage Y n ⟶ postnikovStage X n where
  app q := TypeCat.ofHom <| Quotient.map' (f.app q) fun σ τ h k hk φ =>
    (ConcreteCategory.congr_hom (f.naturality φ.op) σ).symm.trans
      ((congrArg (f.app (op ⦋k⦌)) (h k hk φ)).trans (ConcreteCategory.congr_hom (f.naturality φ.op) τ))
  naturality _ _ φ := by
    ext x; exact Quotient.inductionOn x fun σ => congrArg postnikovMk (ConcreteCategory.congr_hom (f.naturality φ) σ)

lemma postnikovProj_natural {Y X : SSet.{0}} (f : Y ⟶ X) (n : ℕ) :
    f ≫ postnikovProj X n = postnikovProj Y n ≫ postnikovMap f n := rfl

lemma postnikovStep_natural {Y X : SSet.{0}} (f : Y ⟶ X) (n : ℕ) :
    postnikovMap f (n + 1) ≫ postnikovStep X n = postnikovStep Y n ≫ postnikovMap f n := by
  ext q x; exact Quotient.inductionOn x fun _ => rfl

/-- Functorial map on `n`-th Postnikov fibers induced by a pointed map `f : Y ⟶ X`. -/
def postnikovFiberMap {Y X : SSet.{0}} (f : Y ⟶ X) {y₀ : Y _⦋0⦌} {x₀ : X _⦋0⦌}
    (hf : f.app (op ⦋0⦌) y₀ = x₀) (n : ℕ) :
    (postnikovFiber Y n y₀ : SSet.{0}) ⟶ (postnikovFiber X n x₀ : SSet.{0}) where
  app q := TypeCat.ofHom fun z =>
    ⟨(postnikovMap f (n + 1)).app q z.1,
      (kanFiber_mem_iff (postnikovStep X n) (postnikovBase X n x₀) _).mpr (by
        have hstep := ConcreteCategory.congr_hom (NatTrans.congr_app (postnikovStep_natural f n) q) z.1
        have hz := (kanFiber_mem_iff (postnikovStep Y n) (postnikovBase Y n y₀) _).mp z.2
        change ((postnikovMap f (n + 1) ≫ postnikovStep X n).app q z.1) = _
        rw [hstep]; change (postnikovMap f n).app q ((postnikovStep Y n).app q z.1) = _
        rw [hz]
        exact (ConcreteCategory.congr_hom ((postnikovMap f n).naturality (toZero q.unop).op) (postnikovBase Y n y₀)).trans
          (congrArg ((postnikovStage X n).map (toZero q.unop).op)
            (show (postnikovMap f n).app (op ⦋0⦌) (postnikovBase Y n y₀) = postnikovBase X n x₀ from congrArg postnikovMk hf)))⟩
  naturality _ _ _ := by ext z; apply Subtype.ext; exact ConcreteCategory.congr_hom ((postnikovMap f (n + 1)).naturality _) z.1

lemma postnikovFiberMap_incl {Y X : SSet.{0}} (f : Y ⟶ X) {y₀ : Y _⦋0⦌} {x₀ : X _⦋0⦌}
    (hf : f.app (op ⦋0⦌) y₀ = x₀) (n : ℕ) :
    postnikovFiberMap f hf n ≫ (postnikovFiber X n x₀).ι =
      (postnikovFiber Y n y₀).ι ≫ postnikovMap f (n + 1) := rfl

lemma postnikovFiberMap_base {Y X : SSet.{0}} (f : Y ⟶ X) {y₀ : Y _⦋0⦌} {x₀ : X _⦋0⦌}
    (hf : f.app (op ⦋0⦌) y₀ = x₀) (n : ℕ) :
    (postnikovFiberMap f hf n).app (op ⦋0⦌) (postnikovFiberBase Y n y₀) = postnikovFiberBase X n x₀ :=
  Subtype.ext (congrArg postnikovMk hf)

/-- If `f_*` on `π_{n+2}` factors through `× 2`, then `postnikovFiberMap f hf (n + 1)` induces
`0` on `H^q(-; 𝔽₂)` for all `1 ≤ q < 2 * (n + 2)`. -/
theorem postnikovFiber_coh_zero_of_two_factor {Y X : SSet.{0}} [KanComplex Y] [KanComplex X]
    (f : Y ⟶ X) {y₀ : Y _⦋0⦌} {x₀ : X _⦋0⦌} (hf : f.app (op ⦋0⦌) y₀ = x₀) (n : ℕ)
    (hfac : ∃ ψ : Additive (kanPi Y y₀ (n + 2)) →+ Additive (kanPi X x₀ (n + 2)),
      ∀ a, (2 : ℤ) • ψ a = (kanPiMonoidHom f hf (n + 1)).toAdditive a)
    {q : ℕ} (hq1 : 1 ≤ q) (hqm : q < 2 * (n + 2)) :
    Mod2CapProduct.cohomologyMap (postnikovFiberMap f hf (n + 1)) q = 0 := by
  let FY := postnikovFiber Y (n + 1) y₀; let FX := postnikovFiber X (n + 1) x₀
  let GY := Additive (kanPi Y y₀ (n + 2)); let GX := Additive (kanPi X x₀ (n + 2))
  let KY := simplicialEM GY (n + 2); let KX := simplicialEM GX (n + 2)
  obtain ⟨αY, βY, hαY0, hβY0, _, hYcoh⟩ := postnikovFiber_equiv_em y₀ (n + 1) (fun a b => mul_comm a b)
  obtain ⟨αX, βX, hαX0, hβX0, _, hXcoh⟩ := postnikovFiber_equiv_em x₀ (n + 1) (fun a b => mul_comm a b)
  let h : KY ⟶ KX := βY ≫ postnikovFiberMap f hf (n + 1) ≫ αX
  have hh0 : h.app (op ⦋0⦌) (simplicialEMBase GY (n + 2)) = simplicialEMBase GX (n + 2) := by
    change αX.app (op ⦋0⦌) ((postnikovFiberMap f hf (n + 1)).app (op ⦋0⦌) (βY.app (op ⦋0⦌) (simplicialEMBase GY (n + 2)))) = _
    rw [hβY0, postnikovFiberMap_base, hαX0]
  have hpi_two : ∃ ψK : GY →+ GX,
      ∀ a : Additive (kanPi KY (simplicialEMBase GY (n + 2)) (n + 2)),
        (kanPiMonoidHom h hh0 (n + 1)).toAdditive a =
          (kanPiMonoidHom (emAddHomMap ((2 : ℤ) • ψK) (n + 2)) (emAddHomMap_base _ _) (n + 1)).toAdditive a := by
    rcases hfac with ⟨ψ, hψ⟩
    let eKY : Additive (kanPi KY (simplicialEMBase GY (n + 2)) (n + 2)) ≃+ GY :=
      (kanPiSimplicialEMEquiv GY (n + 1) (n + 2)).trans (relSimpCohomologyTopEquiv GY (n + 2))
    let eKX : Additive (kanPi KX (simplicialEMBase GX (n + 2)) (n + 2)) ≃+ GX :=
      (kanPiSimplicialEMEquiv GX (n + 1) (n + 2)).trans (relSimpCohomologyTopEquiv GX (n + 2))
    let eFY := MulEquiv.toAdditive (postnikovFiber_kanPiMulEquiv y₀ (n + 1))
    let eFX := MulEquiv.toAdditive (postnikovFiber_kanPiMulEquiv x₀ (n + 1))
    let ψ_F : Additive (kanPi FY (postnikovFiberBase Y (n + 1) y₀) (n + 2)) →+
        Additive (kanPi FX (postnikovFiberBase X (n + 1) x₀) (n + 2)) :=
      eFX.symm.toAddMonoidHom.comp (ψ.comp eFY.toAddMonoidHom)
    have hF_two : ∀ u, (2 : ℤ) • ψ_F u = (kanPiMonoidHom (postnikovFiberMap f hf (n + 1)) (postnikovFiberMap_base f hf (n + 1)) (n + 1)).toAdditive u := fun u => by
      apply eFX.injective; rw [map_zsmul]
      dsimp only [ψ_F]; simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, eFX.apply_symm_apply]
      rw [hψ (eFY u)]
      apply (MulEquiv.toAdditive (postnikovProj_kanPiMulEquiv x₀ (le_refl (n + 2)))).injective
      have hproj : kanPiMap (postnikovProj Y (n + 2)) rfl (n + 2) (Additive.toMul (eFY u)) =
          kanPiMap FY.ι rfl (n + 2) (Additive.toMul u) := (postnikovProj_kanPiMulEquiv y₀ (le_refl (n + 2))).apply_symm_apply _
      have hprojX : kanPiMap (postnikovProj X (n + 2)) rfl (n + 2) (Additive.toMul (eFX ((kanPiMonoidHom (postnikovFiberMap f hf (n + 1)) (postnikovFiberMap_base f hf (n + 1)) (n + 1)).toAdditive u))) =
          kanPiMap FX.ι rfl (n + 2) (kanPiMap (postnikovFiberMap f hf (n + 1)) (postnikovFiberMap_base f hf (n + 1)) (n + 2) (Additive.toMul u)) :=
        (postnikovProj_kanPiMulEquiv x₀ (le_refl (n + 2))).apply_symm_apply _
      apply Additive.toMul.injective
      change kanPiMap (postnikovProj X (n + 2)) rfl (n + 2) (kanPiMap f hf (n + 2) (Additive.toMul (eFY u))) =
        kanPiMap (postnikovProj X (n + 2)) rfl (n + 2) (Additive.toMul (eFX _))
      rw [hprojX, ← kanPiMap_comp, ← kanPiMap_comp]
      have hpm0 : (postnikovMap f (n + 2)).app (op ⦋0⦌) (postnikovBase Y (n + 2) y₀) = postnikovBase X (n + 2) x₀ :=
        congrArg postnikovMk hf
      change kanPiMap (postnikovProj Y (n + 2) ≫ postnikovMap f (n + 2)) hpm0 (n + 2) (Additive.toMul (eFY u)) =
        kanPiMap (FY.ι ≫ postnikovMap f (n + 2)) hpm0 (n + 2) (Additive.toMul u)
      rw [kanPiMap_comp (hf := rfl) (hg := hpm0), kanPiMap_comp (hf := rfl) (hg := hpm0), hproj]; rfl
    let ψK : GY →+ GX := eKX.toAddMonoidHom.comp ((kanPiMonoidHom αX hαX0 (n + 1)).toAdditive.comp
      (ψ_F.comp ((kanPiMonoidHom βY hβY0 (n + 1)).toAdditive.comp eKY.symm.toAddMonoidHom)))
    refine ⟨ψK, fun a => ?_⟩
    apply eKX.injective
    have hem_eval : ∀ (θ : GY →+ GX) (u : Additive (kanPi KY (simplicialEMBase GY (n + 2)) (n + 2))),
        eKX ((kanPiMonoidHom (emAddHomMap θ (n + 2)) (emAddHomMap_base θ (n + 2)) (n + 1)).toAdditive u) = θ (eKY u) := fun θ u => by
      obtain ⟨v, rfl⟩ := Additive.ofMul.surjective u; exact Quot.inductionOn v fun _ => rfl
    rw [hem_eval ((2 : ℤ) • ψK) a]
    have hcomp_a : (kanPiMonoidHom h hh0 (n + 1)).toAdditive a =
        (kanPiMonoidHom αX hαX0 (n + 1)).toAdditive
          ((kanPiMonoidHom (postnikovFiberMap f hf (n + 1)) (postnikovFiberMap_base f hf (n + 1)) (n + 1)).toAdditive
            ((kanPiMonoidHom βY hβY0 (n + 1)).toAdditive a)) := by
      apply Additive.toMul.injective
      have hfa : ((postnikovFiberMap f hf (n + 1) ≫ αX).app (op ⦋0⦌)) (postnikovFiberBase Y (n + 1) y₀) =
          simplicialEMBase GX (n + 2) := by
        change αX.app (op ⦋0⦌) ((postnikovFiberMap f hf (n + 1)).app (op ⦋0⦌) (postnikovFiberBase Y (n + 1) y₀)) = _
        rw [postnikovFiberMap_base, hαX0]
      change kanPiMap (βY ≫ postnikovFiberMap f hf (n + 1) ≫ αX) hh0 (n + 2) (Additive.toMul a) = _
      rw [kanPiMap_comp (hf := hβY0) (hg := hfa),
        kanPiMap_comp (hf := postnikovFiberMap_base f hf (n + 1)) (hg := hαX0)]; rfl
    rw [hcomp_a, ← hF_two, map_zsmul, map_zsmul]; dsimp only [ψK]; simp [eKY.symm_apply_apply]
  rcases hpi_two with ⟨ψK, hψK⟩
  have hh_coh : Mod2CapProduct.cohomologyMap h q = 0 := by
    rw [em_cohomologyMap_eq_of_kanPi_eq n h (emAddHomMap ((2 : ℤ) • ψK) (n + 2)) hh0 (emAddHomMap_base _ _)
      (funext fun a => congrArg Additive.toMul (hψK (Additive.ofMul a))) q]
    have hcomp : emAddHomMap ((2 : ℤ) • ψK) (n + 2) =
        emAddHomMap ψK (n + 2) ≫ emAddHomMap ((2 : ℤ) • AddMonoidHom.id GX) (n + 2) := rfl
    rw [hcomp]; apply LinearMap.ext; intro u
    refine Submodule.Quotient.induction_on _ u fun α => ?_
    change Mod2CapProduct.cohomologyMap (emAddHomMap ψK (n + 2)) q
      (Mod2CapProduct.cohomologyMap (emAddHomMap ((2 : ℤ) • AddMonoidHom.id GX) (n + 2)) q (cohomologyMk KX q α)) = 0
    rw [emTwoMul_cohomology_zero GX (by omega) hq1 hqm, LinearMap.zero_apply, map_zero]
  apply LinearMap.ext; intro u
  apply (simpCohomologyZMod2Equiv FY q).symm.injective; rw [LinearMap.zero_apply, map_zero]
  have h1 : (simpCohomologyZMod2Equiv FY q).symm (Mod2CapProduct.cohomologyMap (postnikovFiberMap f hf (n + 1)) q u) =
      cohomologyMap (ZMod 2) (postnikovFiberMap f hf (n + 1)) q ((simpCohomologyZMod2Equiv FX q).symm u) :=
    Submodule.Quotient.induction_on _ u fun _ => rfl
  rw [h1]
  have hL := DFunLike.congr_fun (hYcoh (ZMod 2) q).2 ((cohomologyMap (ZMod 2) (postnikovFiberMap f hf (n + 1)) q) ((simpCohomologyZMod2Equiv FX q).symm u))
  have hR := DFunLike.congr_fun (hXcoh (ZMod 2) q).2 ((simpCohomologyZMod2Equiv FX q).symm u)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hL hR
  change cohomologyMap (ZMod 2) αX q (cohomologyMap (ZMod 2) βX q ((simpCohomologyZMod2Equiv FX q).symm u)) =
    (simpCohomologyZMod2Equiv FX q).symm u at hR
  rw [← hL, ← hR]
  have hcomp3 : cohomologyMap (ZMod 2) βY q (cohomologyMap (ZMod 2) (postnikovFiberMap f hf (n + 1)) q
      (cohomologyMap (ZMod 2) αX q (cohomologyMap (ZMod 2) βX q ((simpCohomologyZMod2Equiv FX q).symm u)))) =
      cohomologyMap (ZMod 2) h q (cohomologyMap (ZMod 2) βX q ((simpCohomologyZMod2Equiv FX q).symm u)) := by
    change _ = cohomologyMap (ZMod 2) (βY ≫ postnikovFiberMap f hf (n + 1) ≫ αX) q _
    rw [cohomologyMap_comp, cohomologyMap_comp]; rfl
  change cohomologyMap (ZMod 2) αY q (cohomologyMap (ZMod 2) βY q (cohomologyMap (ZMod 2) (postnikovFiberMap f hf (n + 1)) q
    (cohomologyMap (ZMod 2) αX q (cohomologyMap (ZMod 2) βX q ((simpCohomologyZMod2Equiv FX q).symm u))))) = 0
  rw [hcomp3]
  have h2 : ∀ c, cohomologyMap (ZMod 2) h q c =
      (simpCohomologyZMod2Equiv KY q).symm (Mod2CapProduct.cohomologyMap h q (simpCohomologyZMod2Equiv KX q c)) := fun c =>
    QuotientAddGroup.induction_on c fun _ => rfl
  rw [h2, hh_coh, LinearMap.zero_apply, map_zero, map_zero]

end PostnikovFactorization

/-! ### 4. Inductive Postnikov Cohomology Vanishing and Mod-2 Dual Divisibility -/

section PostnikovStepAndDual

/-- **Postnikov step vanishing:** for pointed maps `Z --g--> Y --f--> X` of `(m - 1)`-connected
Kan complexes (`m ≥ 2`), `m ≤ n + 2`, `1 ≤ q < 2 * m`, if `(postnikovMap g (n + 1))^* = 0` on `H^q`
and `f_*` on `π_{n+2}` factors through `× 2`, then `(postnikovMap (g ≫ f) (n + 2))^* = 0` on `H^q`. -/
theorem postnikovStage_coh_zero_step {Z Y X : SSet.{0}} [KanComplex Z] [KanComplex Y] [KanComplex X]
    (g : Z ⟶ Y) (f : Y ⟶ X) {z₀ : Z _⦋0⦌} {y₀ : Y _⦋0⦌} {x₀ : X _⦋0⦌}
    (hg : g.app (op ⦋0⦌) z₀ = y₀) (hf : f.app (op ⦋0⦌) y₀ = x₀)
    {m n q : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n + 2) (hq1 : 1 ≤ q) (hqm : q < 2 * m)
    (hY : ∀ j < m, Subsingleton (kanPi Y y₀ j))
    (hg0 : Mod2CapProduct.cohomologyMap (postnikovMap g (n + 1)) q = 0)
    (hfac : ∃ ψ : Additive (kanPi Y y₀ (n + 2)) →+ Additive (kanPi X x₀ (n + 2)),
      ∀ a, (2 : ℤ) • ψ a = (kanPiMonoidHom f hf (n + 1)).toAdditive a) :
    Mod2CapProduct.cohomologyMap (postnikovMap (g ≫ f) (n + 2)) q = 0 := by
  let _ := hg
  have hcomp_coh : ∀ {A B C : SSet.{0}} (a : A ⟶ B) (b : B ⟶ C) (z : Mod2CapProduct.Cohomology C q),
      Mod2CapProduct.cohomologyMap (a ≫ b) q z = Mod2CapProduct.cohomologyMap a q (Mod2CapProduct.cohomologyMap b q z) :=
    fun {A B C} a b z => Submodule.Quotient.induction_on _ z fun _ => rfl
  have hB : ∀ j < m, Subsingleton (kanPi (postnikovStage Y (n + 1)) (postnikovBase Y (n + 1) y₀) j) := fun j hj =>
    (Equiv.ofBijective _ (postnikovProj_kanPi_bijective y₀ (n := n + 1) (by omega))).subsingleton_congr.mp (hY j hj)
  have hF0 : Subsingleton (kanPi (postnikovFiber Y (n + 1) y₀) (postnikovFiberBase Y (n + 1) y₀) 0) :=
    postnikovFiber_kanPi_subsingleton y₀ (n + 1) 0 (by omega)
  have hFcoh : ∀ t, 0 < t → t < n + 2 → Subsingleton (Mod2CapProduct.Cohomology (postnikovFiber Y (n + 1) y₀ : SSet.{0}) t) :=
    fun t ht0 htn => (simpCohomologyZMod2Equiv _ t).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (postnikovFiberBase Y (n + 1) y₀) ht0 htn
        (fun j hj => postnikovFiber_kanPi_subsingleton y₀ (n + 1) j (by omega)))
  have hex := serre_exact_at_total (postnikovStep Y (n + 1)) (postnikovBase Y (n + 1) y₀) hm hB
    (postnikovFiberBase Y (n + 1) y₀) hF0 hFcoh (k := q) hq1 (by omega)
  apply LinearMap.ext; intro u
  have hpm_comp : postnikovMap (g ≫ f) (n + 2) = postnikovMap g (n + 2) ≫ postnikovMap f (n + 2) := by
    ext r x; exact Quotient.inductionOn x fun _ => rfl
  rw [hpm_comp, hcomp_coh]
  let v := Mod2CapProduct.cohomologyMap (postnikovMap f (n + 2)) q u
  have hv_ker : v ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (postnikovFiber Y (n + 1) y₀).ι q) := by
    rw [LinearMap.mem_ker]; dsimp only [v]
    rw [← hcomp_coh, ← postnikovFiberMap_incl f hf (n + 1), hcomp_coh,
      postnikovFiber_coh_zero_of_two_factor f hf n hfac hq1 (by omega), LinearMap.zero_apply]
  change v ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (fiberSubcomplex (postnikovStep Y (n + 1)) (postnikovBase Y (n + 1) y₀)).ι q) at hv_ker
  rw [← hex] at hv_ker; rcases hv_ker with ⟨w, hw⟩
  change Mod2CapProduct.cohomologyMap (postnikovMap g (n + 2)) q v = 0
  rw [← hw, ← hcomp_coh, postnikovStep_natural g (n + 1), hcomp_coh, hg0, LinearMap.zero_apply, map_zero]

/-- In any abelian group `G`, an element killed by every `φ : G →+ ZMod 2` is divisible by `2`. -/
lemma exists_two_smul_of_hom_zmod2_zero {G : Type} [AddCommGroup G] (x : G)
    (h : ∀ φ : G →+ ZMod 2, φ x = 0) : ∃ w : G, (2 : ℤ) • w = x := by
  by_contra hne
  let S : AddSubgroup G := AddMonoidHom.range ((2 : ℤ) • AddMonoidHom.id G)
  have hxS : x ∉ S := fun ⟨w, hw⟩ => hne ⟨w, hw⟩
  let Q := G ⧸ S
  have h2Q : ∀ q : Q, (2 : ℕ) • q = 0 := fun q => QuotientAddGroup.induction_on q fun g => by
    change (QuotientAddGroup.mk ((2 : ℕ) • g) : Q) = 0
    rw [QuotientAddGroup.eq_zero_iff]; exact ⟨g, by change (2 : ℤ) • g = (2 : ℕ) • g; rw [two_zsmul, two_nsmul]⟩
  let _ : Module (ZMod 2) Q :=
    { smul := fun c q => c.val • q
      one_smul := fun q => one_nsmul q
      mul_smul := fun a b q => by
        change (a * b).val • q = a.val • (b.val • q)
        fin_cases a <;> fin_cases b
        · change (0 : ℕ) • q = (0 : ℕ) • ((0 : ℕ) • q); simp
        · change (0 : ℕ) • q = (0 : ℕ) • ((1 : ℕ) • q); simp
        · change (0 : ℕ) • q = (1 : ℕ) • ((0 : ℕ) • q); simp
        · change (1 : ℕ) • q = (1 : ℕ) • ((1 : ℕ) • q); simp
      smul_zero := fun a => nsmul_zero a.val, smul_add := fun a q₁ q₂ => nsmul_add q₁ q₂ a.val
      add_smul := fun a b q => by
        change (a + b).val • q = a.val • q + b.val • q
        fin_cases a <;> fin_cases b
        · change (0 : ℕ) • q = (0 : ℕ) • q + (0 : ℕ) • q; simp
        · change (1 : ℕ) • q = (0 : ℕ) • q + (1 : ℕ) • q; simp
        · change (1 : ℕ) • q = (1 : ℕ) • q + (0 : ℕ) • q; simp
        · change (0 : ℕ) • q = (1 : ℕ) • q + (1 : ℕ) • q; rw [zero_nsmul, one_nsmul, ← two_nsmul, h2Q]
      zero_smul := fun q => zero_nsmul q }
  have hqx : (QuotientAddGroup.mk x : Q) ≠ 0 := mt (QuotientAddGroup.eq_zero_iff x).mp hxS
  let b := Module.Basis.ofVectorSpace (ZMod 2) Q
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp fun h0 => hqx (b.repr.injective (h0.trans (map_zero _).symm))
  exact hi (h (((Finsupp.lapply i).comp b.repr.toLinearMap).toAddMonoidHom.comp (QuotientAddGroup.mk' S)))

/-- Concrete sanity check: multiplication by `2` on `K(ℤ, 2)` induces `0` on `H^2(K(ℤ, 2); 𝔽₂)`. -/
theorem adamsPostnikovDivisibility_sanity :
    Mod2CapProduct.cohomologyMap (emAddHomMap ((2 : ℤ) • AddMonoidHom.id ℤ) 2) 2 = 0 :=
  emTwoMul_cohomology_zero ℤ (by omega) (by omega) (by omega)

end PostnikovStepAndDual

end SymmetryPhysics.Topology.GeometricBordism.AdamsPostnikovDivisibility
