/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalCohomology
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralThomIsomorphism
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralSphereHomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2GysinSequence

/-!
# Integral and Rational Gysin Long Exact Sequences for Oriented Vector Bundles

Builds on `RationalCohomology` and `IntegralThomIsomorphism` to prove:

1. **Integral disk/sphere Thom comparisons (`intDiskBundleRelEquiv`, `intDiskSphereRelEquiv`,
   `intDiskSphereThomEquiv`, `intRelToAbs_diskSphereThomEquiv`).**
2. **Integral & rational Gysin long exact sequences (`intGysinPullback`, `intGysinCup`,
   `intGysinPush`, `intGysinPullback_injective_of_lt`, `intGysinPullback_bijective_of_lt_pred`,
   `intGysin_exact_at_base/sphere/cup`, and their `ℚ ⊗_ℤ -` counterparts via flatness of `ℚ`).**
3. **Odd-rank Euler 2-torsion (`two_smul_eulerClass_of_odd`,
   `mapRatTensorMod_intGysinCup_eq_zero_of_odd`):** `2 • e(E, O) = 0` for odd-rank oriented
   vector bundles, so cup product with `e(E, O)` vanishes after tensoring with `ℚ`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial FiberBundle Topology
open scoped BigOperators TensorProduct Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalTopology

open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 0. Rational Universal Coefficient Base-Change -/

private def homToTorsionFreeEquivFunQ {H R : Type*} [AddCommGroup H] [CommRing R] [Module.IsTorsionFree ℤ R]
    {r : ℕ} (b : Module.Basis (Fin r) ℤ (H ⧸ Submodule.torsion ℤ H)) : (H →ₗ[ℤ] R) ≃ₗ[R] (Fin r → R) := by
  let T := Submodule.torsion ℤ H
  let lift (i : Fin r) : H := Classical.choose (Submodule.Quotient.mk_surjective T (b i))
  have hlift : ∀ i, T.mkQ (lift i) = b i := fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective T (b i))
  refine LinearEquiv.ofLinearMap { toFun := fun φ i => φ (lift i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    { toFun := fun v =>
        { toFun := fun z => ∑ i : Fin r, (b.repr (T.mkQ z) i) • v i
          map_add' := fun _ _ => by simp only [map_add, Finsupp.add_apply, add_zsmul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum]; rfl }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => LinearMap.ext fun z => by
        change ∑ i : Fin r, (b.repr (T.mkQ z) i) • (c * v i) = c * ∑ i : Fin r, (b.repr (T.mkQ z) i) • v i
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [zsmul_eq_mul]; ring }
    (LinearMap.ext fun v => funext fun i => by change ∑ j : Fin r, (b.repr (T.mkQ (lift i)) j) • v j = v i; rw [hlift i, b.repr_self]; simp [Finsupp.single_apply])
    (LinearMap.ext fun φ => LinearMap.ext fun z => by
      have hkill : ∀ w ∈ T, φ w = 0 := fun w ⟨⟨m, hm⟩, hmw⟩ =>
        (Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance m (φ w) (by rw [← map_zsmul, show m • w = 0 from hmw, map_zero])).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hm)
      let z' : H := ∑ i : Fin r, (b.repr (T.mkQ z) i) • lift i
      have hdiff : z - z' ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (by
        change T.mkQ (z - z') = 0; rw [map_sub, map_sum]
        have hz' : ∑ i : Fin r, T.mkQ ((b.repr (T.mkQ z) i) • lift i) = T.mkQ z := by
          conv_rhs => rw [← b.sum_repr (T.mkQ z)]
          exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hlift i]
        rw [hz', sub_self])
      change ∑ i : Fin r, (b.repr (T.mkQ z) i) • φ (lift i) = φ z
      rw [show φ z = φ z' from sub_eq_zero.mp (by rw [← map_sub]; exact hkill _ hdiff), map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_zsmul φ _ _).symm)

/-- **Universal Coefficient Base-Change over `ℚ`:** whenever `H_k(S; ℤ)` and `H_{k-1}(S; ℤ)` are
finitely generated over `ℤ`, `ℚ ⊗_ℤ H^k(S; ℤ) →ₗ[ℚ] H^k(S; ℚ)` is bijective. -/
theorem intTensorRatToRat_bijective (S : SSet.{0}) (k : ℕ)
    (hfin_k : Module.Finite ℤ (IntHomology S k))
    (hfin_prev : k = 0 ∨ Module.Finite ℤ (IntHomology S (k - 1))) :
    Function.Bijective (intTensorRatToRat S k) := by
  have hcomp_bij : Function.Bijective ((ratKronecker S k).comp (intTensorRatToRat S k)) := by
    let T_H := Submodule.torsion ℤ (IntHomology S k); let T_C := Submodule.torsion ℤ (IntCohomology S k)
    have : Module.Finite ℤ (IntHomology S k ⧸ T_H) := Module.Finite.of_surjective T_H.mkQ (Submodule.Quotient.mk_surjective T_H)
    have : Module.IsTorsionFree ℤ (IntHomology S k ⧸ T_H) := Module.isTorsionFree_iff_smul_eq_zero.mpr fun m q hmq => by
      by_cases hm : m = 0; · exact Or.inl hm
      · refine Or.inr (Quotient.inductionOn' q (fun a hma => ?_) hmq)
        rcases (Submodule.Quotient.mk_eq_zero _).mp hma with ⟨⟨b, hb⟩, hba⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨b * m, mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb) hm)⟩, by change (b * m) • a = 0; rw [mul_smul]; exact hba⟩
    obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := IntHomology S k ⧸ T_H)
    let eC : (IntCohomology S k ⧸ T_C) ≃ₗ[ℤ] (IntHomology S k →ₗ[ℤ] ℤ) :=
      (Submodule.quotEquivOfEq _ _ (intHomologyKronecker_ker_eq_torsion S k hfin_prev).symm).trans
        (LinearEquiv.ofBijective (Submodule.liftQ _ (intHomologyKronecker S k) le_rfl)
          ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
            fun φ => by obtain ⟨α, rfl⟩ := intHomologyKronecker_surjective S k φ; exact ⟨Submodule.Quotient.mk α, rfl⟩⟩)
    let eFreeFin : (IntCohomology S k ⧸ T_C) ≃ₗ[ℤ] (Fin r → ℤ) := eC.trans (homToTorsionFreeEquivFunQ b)
    let eHomQ : (IntHomology S k →ₗ[ℤ] ℚ) ≃ₗ[ℚ] (Fin r → ℚ) := homToTorsionFreeEquivFunQ b
    let liftC (i : Fin r) : IntCohomology S k := Classical.choose (Submodule.Quotient.mk_surjective T_C (eFreeFin.symm (Pi.single (M := fun _ => ℤ) i 1)))
    have hliftC : ∀ i, T_C.mkQ (liftC i) = eFreeFin.symm (Pi.single (M := fun _ => ℤ) i 1) :=
      fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective T_C (eFreeFin.symm (Pi.single (M := fun _ => ℤ) i 1)))
    let eTens : TensorProduct ℤ ℚ (IntCohomology S k) ≃ₗ[ℚ] (Fin r → ℚ) := by
      let fwd : TensorProduct ℤ ℚ (IntCohomology S k) →ₗ[ℚ] (Fin r → ℚ) := TensorProduct.AlgebraTensorModule.lift
        { toFun := fun c =>
            { toFun := fun α i => c * (eFreeFin (T_C.mkQ α) i : ℚ)
              map_add' := fun _ _ => funext fun _ => by simp [map_add, mul_add]
              map_smul' := fun _ _ => funext fun _ => by simp [zsmul_eq_mul]; ring }
          map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [add_mul]
          map_smul' := fun c₁ c₂ => LinearMap.ext fun α => funext fun i => by
            change (c₁ * c₂) * (eFreeFin (T_C.mkQ α) i : ℚ) = c₁ * (c₂ * (eFreeFin (T_C.mkQ α) i : ℚ)); ring }
      let bwd : (Fin r → ℚ) →ₗ[ℚ] TensorProduct ℤ ℚ (IntCohomology S k) :=
        { toFun := fun v => ∑ i : Fin r, v i ⊗ₜ[ℤ] liftC i
          map_add' := fun _ _ => by simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => rfl }
      refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun v => funext fun j => ?_)
        (LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun c α => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2]))
      · change fwd (∑ i : Fin r, v i ⊗ₜ[ℤ] liftC i) j = v j; rw [map_sum, Finset.sum_apply]
        have ht : ∀ i : Fin r, fwd (v i ⊗ₜ[ℤ] liftC i) j = v i * ((Pi.single (M := fun _ => ℤ) i 1 j : ℤ) : ℚ) := fun i => by
          change v i * (eFreeFin (T_C.mkQ (liftC i)) j : ℚ) = _; rw [hliftC i, eFreeFin.apply_symm_apply]
        simp [ht, Pi.single_apply]
      · change (∑ i : Fin r, (c * (eFreeFin (T_C.mkQ α) i : ℚ)) ⊗ₜ[ℤ] liftC i) = c ⊗ₜ[ℤ] α
        let α' : IntCohomology S k := ∑ i : Fin r, (eFreeFin (T_C.mkQ α) i) • liftC i
        have hdiff : α - α' ∈ T_C := (Submodule.Quotient.mk_eq_zero T_C).mp (by
          apply eFreeFin.injective; rw [map_zero]; funext j; change eFreeFin (T_C.mkQ (α - α')) j = 0
          rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero]; simp [α', map_sum, map_zsmul, hliftC, eFreeFin.apply_symm_apply, Pi.single_apply])
        have hkill : c ⊗ₜ[ℤ] (α - α') = 0 := by
          rcases hdiff with ⟨⟨m, hm⟩, hma⟩
          have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hm)
          calc c ⊗ₜ[ℤ] (α - α') = (m • (c / (m : ℚ))) ⊗ₜ[ℤ] (α - α') := by congr 1; rw [zsmul_eq_mul, mul_div_cancel₀ c hmQ]
            _ = (c / (m : ℚ)) ⊗ₜ[ℤ] (m • (α - α')) := tmul_zsmul_rat m _ _
            _ = 0 := by rw [show m • (α - α') = 0 from hma, TensorProduct.tmul_zero]
        rw [show c ⊗ₜ[ℤ] α = c ⊗ₜ[ℤ] α' from sub_eq_zero.mp (by rw [← TensorProduct.tmul_sub]; exact hkill), TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show c * (eFreeFin (T_C.mkQ α) i : ℚ) = (eFreeFin (T_C.mkQ α) i) • c by rw [zsmul_eq_mul, mul_comm]]
        exact tmul_zsmul_rat _ _ _
    have hcomm : (ratKronecker S k).comp (intTensorRatToRat S k) = eHomQ.symm.toLinearMap.comp eTens.toLinearMap := by
      refine LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun c α => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      apply eHomQ.injective; change eHomQ (ratKronecker S k (intTensorRatToRat S k (c ⊗ₜ[ℤ] α))) = eHomQ (eHomQ.symm (eTens (c ⊗ₜ[ℤ] α)))
      rw [eHomQ.apply_symm_apply]; funext i
      have hkr : ∀ (a : IntCohomology S k) (z : IntHomology S k),
          ratKronecker S k (intTensorRatToRat S k (c ⊗ₜ[ℤ] a)) z = c * ((intHomologyKronecker S k a z : ℤ) : ℚ) := fun a z => by
        rw [intTensorRatToRat_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]; congr 1
        refine Quotient.inductionOn₂' a z fun α' c' => ?_
        change ratKroneckerChain S k (fun σ => (α'.1 σ : ℚ)) c'.1 = ((intKronecker S k α'.1 c'.1 : ℤ) : ℚ)
        refine Finsupp.induction_linear c'.1 (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by simp [mul_comm]
      exact hkr α (Classical.choose (Submodule.Quotient.mk_surjective T_H (b i)))
    rw [hcomm]; exact eHomQ.symm.bijective.comp eTens.bijective
  exact ⟨fun _ _ h => hcomp_bij.1 (by simp [h]), fun y => by obtain ⟨x, hx⟩ := hcomp_bij.2 (ratKronecker S k y); exact ⟨x, (ratKronecker_bijective S k).1 hx⟩⟩

/-! ### 1. Integral Disk and Sphere Pair Equivalences -/

section IntegralDiskSphere

private lemma pos_convex_comb' {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 < a) : 0 < (1 - s) + s * a := by
  rcases eq_or_lt_of_le hs0 with rfl | h; · linarith
  · linarith [mul_pos h ha]

private lemma norm_radial_le_one' (v c : ℝ) (hc : 0 < c) : |(1 : ℝ) / max c v| * v ≤ 1 := by
  have hm : 0 < max c v := lt_of_lt_of_le hc (le_max_left c v)
  rw [abs_of_pos (one_div_pos.mpr hm), one_div_mul_eq_div]; exact (div_le_one hm).mpr (le_max_right c v)

lemma intTopCohomologyMap_comp_eq_rg {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopCohomology Z k) :
    intTopCohomologyMap f k (intTopCohomologyMap g k x) = intTopCohomologyMap h k x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

lemma intTopRelCohomologyMap_comp_eq_rg {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

lemma intTopCohomologyMap_id_rg {X : Type} [TopologicalSpace X] {f : C(X, X)} (hid : ∀ x, f x = x) (k : ℕ) (x : IntTopCohomology X k) :
    intTopCohomologyMap f k x = x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; exact hid _))))

private def intSubspaceIso (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom := { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm
              ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩, ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
           naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
  inv := { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
              by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
           naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl

private lemma intCohomologyMap_bijective_of_iso {S₁ S₂ : SSet.{0}} (e : S₁ ≅ S₂) (n : ℕ) :
    Function.Bijective (intCohomologyMap e.hom n) :=
  Function.bijective_iff_has_inverse.mpr ⟨intCohomologyMap e.inv n,
    fun x => Quotient.inductionOn' x fun α => congrArg (intCohomologyMk S₂ n) (Subtype.ext (funext fun σ =>
      congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋n⦌)) σ))),
    fun y => Quotient.inductionOn' y fun α => congrArg (intCohomologyMk S₁ n) (Subtype.ext (funext fun σ =>
      congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋n⦌)) σ)))⟩

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

private theorem intDiskBundleRelMap_bijective
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) :
    Function.Bijective (intTopRelCohomologyMap (A := diskNonzeroSet F E) (B := nonzeroSet F E)
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m) := by
  let incl : C(DiskBundle F E, Bundle.TotalSpace F E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : Set.MapsTo incl (diskNonzeroSet F E) (nonzeroSet F E) := fun _ h => h
  let retr : C(Bundle.TotalSpace F E, DiskBundle F E) :=
    ⟨fun p => ⟨Bundle.TotalSpace.mk' F p.1 ((1 / max 1 ‖p.2‖) • p.2), by
      change ‖(1 / max 1 ‖p.2‖) • p.2‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs]; exact norm_radial_le_one' ‖p.2‖ 1 zero_lt_one⟩,
      (continuous_bundle_smul E (continuous_const.div (continuous_const.max hnorm)
        (fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))) continuous_id).subtype_mk fun p => by
        change ‖(1 / max 1 ‖p.2‖) • p.2‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs]; exact norm_radial_le_one' ‖p.2‖ 1 zero_lt_one⟩
  have hretr : Set.MapsTo retr (nonzeroSet F E) (diskNonzeroSet F E) := fun _ hp =>
    smul_ne_zero (ne_of_gt (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))) hp
  let H : ContinuousMap.Homotopy (ContinuousMap.id (Bundle.TotalSpace F E)) (incl.comp retr) :=
    { toFun := fun q => Bundle.TotalSpace.mk' F q.2.1 (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (1 / max 1 ‖q.2.2‖)) • q.2.2)
      continuous_toFun := continuous_bundle_smul E ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div (continuous_const.max (hnorm.comp continuous_snd))
          (fun q => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))))) continuous_snd
      map_zero_left := fun ⟨_, _⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))
      map_one_left := fun ⟨_, _⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [incl, retr])) }
  exact Function.bijective_iff_has_inverse.mpr ⟨intTopRelCohomologyMap retr hretr m,
    fun z => by
      have h1 := intTopRelCohomologyMap_comp_eq_rg (f := retr) (g := incl) (h := incl.comp retr)
        (hf := hretr) (hg := hincl) (hh := fun _ h => hincl (hretr h)) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := nonzeroSet F E) (B := nonzeroSet F E)
        (f := ContinuousMap.id _) (g := incl.comp retr) (hf := fun _ h => h) (hg := fun _ h => hincl (hretr h))
        ⟨H, fun s p hp => smul_ne_zero (ne_of_gt (pos_convex_comb' s.2.1 s.2.2 (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))) hp⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl,
    fun z => (intTopRelCohomologyMap_comp_eq_rg (h := ContinuousMap.id _) (hh := fun _ h => h)
      (fun ⟨⟨_, v⟩, hv⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by change (1 / max 1 ‖v‖) • v = v; rw [max_eq_left hv, div_one, one_smul])))) m z).trans
      (Quotient.inductionOn' z fun _ => rfl)⟩

/-- Integral radial deformation retraction `(E, E \ 0) ≃ (D(E), D(E) \ 0)`. -/
def intDiskBundleRelEquiv (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) :
    IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) m ≃ₗ[ℤ] IntTopRelCohomology (DiskBundle F E) (diskNonzeroSet F E) m :=
  LinearEquiv.ofBijective _ (intDiskBundleRelMap_bijective E hnorm m)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma diskSphere_mapsTo_diskNonzero : Set.MapsTo (ContinuousMap.id (DiskBundle F E)) (diskSphereSet F E) (diskNonzeroSet F E) :=
  fun p hp hv => by change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp

private theorem intDiskSphereRelMap_bijective (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) :
    Function.Bijective (intTopRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) (diskSphere_mapsTo_diskNonzero (F := F) (E := E)) m) := by
  have hSph := diskSphere_mapsTo_diskNonzero (F := F) (E := E)
  let jS : C(↥(diskSphereSet F E), ↥(diskNonzeroSet F E)) := ⟨fun p => ⟨p.1, hSph p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let rS : C(↥(diskNonzeroSet F E), ↥(diskSphereSet F E)) :=
    { toFun := fun p => ⟨⟨Bundle.TotalSpace.mk' F p.1.1.1 ((1 / ‖p.1.1.2‖) • p.1.1.2), by
        have hpos : 0 < ‖p.1.1.2‖ := norm_pos_iff.mpr p.2
        change ‖(1 / ‖p.1.1.2‖) • p.1.1.2‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel hpos.ne']⟩,
        by have hpos : 0 < ‖p.1.1.2‖ := norm_pos_iff.mpr p.2
           change ‖(1 / ‖p.1.1.2‖) • p.1.1.2‖ = 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel hpos.ne']⟩
      continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_bundle_smul E
        (continuous_const.div (hnorm.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun p => norm_ne_zero_iff.mpr p.2))
        (continuous_subtype_val.comp continuous_subtype_val))) }
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥(diskNonzeroSet F E)) (jS.comp rS) :=
    { toFun := fun q => ⟨⟨Bundle.TotalSpace.mk' F q.2.1.1.1 (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (1 / ‖q.2.1.1.2‖)) • q.2.1.1.2), by
        have hpos : 0 < ‖q.2.1.1.2‖ := norm_pos_iff.mpr q.2.2
        have hc := pos_convex_comb' q.1.2.1 q.1.2.2 (one_div_pos.mpr hpos)
        change ‖((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (1 / ‖q.2.1.1.2‖)) • q.2.1.1.2‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, add_mul, mul_assoc, one_div_mul_cancel hpos.ne', mul_one]
        have := q.2.1.2; nlinarith [q.1.2.1, q.1.2.2]⟩,
        smul_ne_zero (ne_of_gt (pos_convex_comb' q.1.2.1 q.1.2.2 (one_div_pos.mpr (norm_pos_iff.mpr q.2.2)))) q.2.2⟩
      continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_bundle_smul E
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div
            (hnorm.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) (fun q => norm_ne_zero_iff.mpr q.2.2))))
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
      map_zero_left := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))
      map_one_left := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [jS, rS])))) }
  have hjS : ∀ k, Function.Bijective (intTopCohomologyMap jS k) := fun k => Function.bijective_iff_has_inverse.mpr ⟨intTopCohomologyMap rS k,
    fun z => by rw [intTopCohomologyMap_comp_eq_rg (h := jS.comp rS) (fun _ => rfl), ← intTopCohomologyMap_eq_of_homotopy H k, intTopCohomologyMap_id_rg (fun _ => rfl)],
    fun z => by rw [intTopCohomologyMap_comp_eq_rg (h := ContinuousMap.id _) (fun ⟨⟨⟨_, v⟩, _⟩, hv⟩ =>
      Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by change (1 / ‖v‖) • v = v; rw [hv, div_one, one_smul]))))), intTopCohomologyMap_id_rg (fun _ => rfl)]⟩
  have hA : ∀ k, Function.Bijective (intCohomologyMap (intSubRestrictHom (topSSetMap (ContinuousMap.id (DiskBundle F E)))
      (A₁ := subspaceSubcomplex (DiskBundle F E) (diskSphereSet F E)) (A₂ := subspaceSubcomplex (DiskBundle F E) (diskNonzeroSet F E))
      (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hSph (hσ ⟨t, rfl⟩))) k) := fun k => by
    let eS := intSubspaceIso (DiskBundle F E) (diskSphereSet F E); let eN := intSubspaceIso (DiskBundle F E) (diskNonzeroSet F E)
    have hfac : intSubRestrictHom (topSSetMap (ContinuousMap.id (DiskBundle F E)))
        (A₁ := subspaceSubcomplex (DiskBundle F E) (diskSphereSet F E)) (A₂ := subspaceSubcomplex (DiskBundle F E) (diskNonzeroSet F E))
        (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hSph (hσ ⟨t, rfl⟩)) = eS.hom ≫ topSSetMap jS ≫ eN.inv := by
      ext _ _; apply Subtype.ext; apply ((TopCat.of (DiskBundle F E)).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl
    have hc : (intCohomologyMap (intSubRestrictHom (topSSetMap (ContinuousMap.id (DiskBundle F E)))
          (A₁ := subspaceSubcomplex (DiskBundle F E) (diskSphereSet F E)) (A₂ := subspaceSubcomplex (DiskBundle F E) (diskNonzeroSet F E))
          (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hSph (hσ ⟨t, rfl⟩))) k : _ → _) =
        intCohomologyMap eS.hom k ∘ intTopCohomologyMap jS k ∘ intCohomologyMap eN.inv k :=
      funext fun z => Quotient.inductionOn' z fun _ => congrArg (intCohomologyMk _ k) (Subtype.ext (by rw [hfac]; rfl))
    rw [hc]; exact (intCohomologyMap_bijective_of_iso eS k).comp ((hjS k).comp (intCohomologyMap_bijective_of_iso eN.symm k))
  exact intRelCohomologyMap_bijective_of_pair (topSSetMap (ContinuousMap.id (DiskBundle F E)))
    (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hSph (hσ ⟨t, rfl⟩))
    (fun k => by convert Function.bijective_id; ext z; exact intTopCohomologyMap_id_rg (fun _ => rfl) k z) hA m

/-- Integral radial deformation retraction `D(E) \ 0 ≃ S(E)`. -/
def intDiskSphereRelEquiv (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) :
    IntTopRelCohomology (DiskBundle F E) (diskNonzeroSet F E) m ≃ₗ[ℤ] IntTopRelCohomology (DiskBundle F E) (diskSphereSet F E) m :=
  LinearEquiv.ofBijective (intTopRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) (diskSphere_mapsTo_diskNonzero (F := F) (E := E)) m)
    (intDiskSphereRelMap_bijective E hnorm m)

lemma intDiskBundleRelEquiv_apply (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) (u : IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) m) :
    intDiskBundleRelEquiv E hnorm m u = intTopRelCohomologyMap (A := diskNonzeroSet F E) (B := nonzeroSet F E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m u := rfl

lemma intDiskSphereRelEquiv_apply (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) (u : IntTopRelCohomology (DiskBundle F E) (diskNonzeroSet F E) m) :
    intDiskSphereRelEquiv E hnorm m u = intTopRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) (diskSphere_mapsTo_diskNonzero (F := F) (E := E)) m u := rfl

end IntegralDiskSphere

/-! ### 2. Integral and Rational Gysin Long Exact Sequences -/

section OrientedGysinSeq

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  (r : ℕ) (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]

def intGysinPullback (m : ℕ) : IntTopCohomology B m →ₗ[ℤ] IntTopCohomology (SphereBundle (EuclideanSpace ℝ (Fin r)) E) m :=
  intTopCohomologyMap (sphereBundleProj r E) m

def intGysinCup (O : OrientedVectorBundle r E) (m : ℕ) : IntTopCohomology B m →ₗ[ℤ] IntTopCohomology B (m + r) where
  toFun x := intCup (topSSet B) x (eulerClass O)
  map_add' _ _ := by rw [map_add, LinearMap.add_apply]
  map_smul' c x := by
    change intCup (topSSet B) (c • x) (eulerClass O) = c • intCup (topSSet B) x (eulerClass O)
    rw [map_zsmul]; rfl

omit [CompactSpace B] in
private theorem intDiskBundleProj_right_inv (m : ℕ) (y : IntTopCohomology (DiskBundle (EuclideanSpace ℝ (Fin r)) E) m) :
    intTopCohomologyMap (diskBundleProj r E) m (intTopCohomologyMap (diskBundleZero r E) m y) = y := by
  let F := EuclideanSpace ℝ (Fin r)
  have hb : ∀ sd : unitInterval × DiskBundle F E, ‖(Bundle.TotalSpace.mk' F sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2)).2‖ ≤ 1 := fun sd => by
    change ‖(1 - (sd.1 : ℝ)) • sd.2.1.2‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr sd.1.2.2)]
    nlinarith [sd.1.2.1, sd.1.2.2, sd.2.2, norm_nonneg sd.2.1.2]
  let H : ContinuousMap.Homotopy (ContinuousMap.id (DiskBundle F E)) ((diskBundleZero r E).comp (diskBundleProj r E)) :=
    { toFun := fun sd => ⟨Bundle.TotalSpace.mk' F sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2), hb sd⟩
      continuous_toFun := (continuous_bundle_smul E (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd)).subtype_mk hb
      map_zero_left := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp)))
      map_one_left := fun ⟨⟨b, v⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by change (1 - (1 : ℝ)) • v = (0 : E b); rw [sub_self, zero_smul]))) }
  exact (intTopCohomologyMap_comp_eq_rg (h := (diskBundleZero r E).comp (diskBundleProj r E)) (fun _ => rfl) m y).trans
    ((LinearMap.congr_fun (intTopCohomologyMap_eq_of_homotopy H m).symm y).trans (intTopCohomologyMap_id_rg (fun _ => rfl) m y))

omit [CompactSpace B] in
private def intDiskBundleProjEquiv (m : ℕ) :
    IntTopCohomology B m ≃ₗ[ℤ] IntTopCohomology (DiskBundle (EuclideanSpace ℝ (Fin r)) E) m where
  toFun := intTopCohomologyMap (diskBundleProj r E) m
  invFun := intTopCohomologyMap (diskBundleZero r E) m
  map_add' := map_add _; map_smul' := map_smul _
  left_inv x := (intTopCohomologyMap_comp_eq_rg (h := ContinuousMap.id B) (fun _ => rfl) m x).trans (intTopCohomologyMap_id_rg (fun _ => rfl) m x)
  right_inv := intDiskBundleProj_right_inv r E m

private def intSphereSubcomplexEquiv (m : ℕ) :
    IntTopCohomology (SphereBundle (EuclideanSpace ℝ (Fin r)) E) m ≃ₗ[ℤ]
      IntCohomology ((subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) : _) : SSet.{0}) m := by
  let eSph : ((subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) : _) : SSet.{0}) ≅
      topSSet (SphereBundle (EuclideanSpace ℝ (Fin r)) E) :=
    { hom := { app := fun k => TypeCat.ofHom fun σ => ((TopCat.of _).toSSetObjEquiv k).symm
                  ⟨fun t => ⟨(((TopCat.of _).toSSetObjEquiv k σ.1) t).1, σ.2 ⟨t, rfl⟩⟩, (continuous_subtype_val.comp ((TopCat.of _).toSSetObjEquiv k σ.1).continuous).subtype_mk _⟩
               naturality := fun _ _ _ => by ext σ; apply ((TopCat.of _).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl }
      inv := { app := fun k => TypeCat.ofHom fun τ => ⟨(topSSetMap (sphereBundleIncl r E)).app k τ, by rintro _ ⟨t, rfl⟩; exact (((TopCat.of _).toSSetObjEquiv k τ) t).2⟩
               naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl }
      hom_inv_id := by ext k σ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv k).injective; exact ContinuousMap.ext fun _ => rfl
      inv_hom_id := by ext k τ; apply ((TopCat.of _).toSSetObjEquiv k).injective; exact ContinuousMap.ext fun _ => rfl }
  exact LinearEquiv.ofBijective (intCohomologyMap eSph.hom m) (intCohomologyMap_bijective_of_iso eSph m)

omit [CompactSpace B] in
private lemma intSphereSubcomplexEquiv_pullback (m : ℕ) (x : IntTopCohomology B m) :
    intSphereSubcomplexEquiv r E m (intGysinPullback r E m x) =
      intCohomologyMap (subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet (EuclideanSpace ℝ (Fin r)) E)).ι m
        (intDiskBundleProjEquiv r E m x) :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ m) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of B).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))

def intDiskSphereThomEquiv (O : OrientedVectorBundle r E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖)) (k : ℕ) :
    IntTopCohomology B k ≃ₗ[ℤ] IntTopRelCohomology (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) (k + r) :=
  (intThomCupEquiv O k).trans ((intDiskBundleRelEquiv E hnorm (k + r)).trans (intDiskSphereRelEquiv E hnorm (k + r)))

private lemma intRelToAbs_cupRelRight (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ}
    (a : IntCohomology S p) (b : IntRelCohomology S A q) :
    intRelToAbs S A (p + q) (intCupRelRight S A a b) = intCup S a (intRelToAbs S A q b) :=
  Quotient.inductionOn₂' a b fun α β => by
    change intRelToAbs S A (p + q) (intCupRelRight S A (intCohomologyMk S p α) (intRelCohomologyMk S A q β)) =
      intCup S (intCohomologyMk S p α) (intCohomologyMk S q ⟨β.1, β.2.2⟩)
    rw [intCupRelRight_mk, intCup_mk]; rfl

private lemma intTopCohomologyMap_cup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {p q : ℕ}
    (a : IntTopCohomology Y p) (b : IntTopCohomology Y q) :
    intTopCohomologyMap f (p + q) (intCup (topSSet Y) a b) = intCup (topSSet X) (intTopCohomologyMap f p a) (intTopCohomologyMap f q b) :=
  Quotient.inductionOn₂' a b fun α β => by
    change intCohomologyMap (topSSetMap f) (p + q) (intCup (topSSet Y) (intCohomologyMk _ p α) (intCohomologyMk _ q β)) = _
    rw [intCup_mk]; change intCohomologyMk _ (p + q) _ = intCup _ (intCohomologyMk _ p _) (intCohomologyMk _ q _); rw [intCup_mk]
    exact congrArg (intCohomologyMk _ (p + q)) (Subtype.ext (funext fun σ =>
      congrArg₂ (· * ·) (congrArg α.1 (ConcreteCategory.congr_hom ((topSSetMap f).naturality (frontFace p q).op) σ).symm)
        (congrArg β.1 (ConcreteCategory.congr_hom ((topSSetMap f).naturality (backFace p q).op) σ).symm)))

private lemma intRelToAbs_topMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) (m : ℕ) (u : IntTopRelCohomology Y B m) :
    intRelToAbs (topSSet X) (subspaceSubcomplex X A) m (intTopRelCohomologyMap f hAB m u) =
      intTopCohomologyMap f m (intRelToAbs (topSSet Y) (subspaceSubcomplex Y B) m u) :=
  (intRelToAbs_natural (topSSetMap f) (A₁ := subspaceSubcomplex X A) (A₂ := subspaceSubcomplex Y B)
    (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hAB (hσ ⟨t, rfl⟩)) m u).symm

omit [CompactSpace B] in
private lemma intRelToAbs_diskSphere_step1 (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖)) (m : ℕ)
    (u : IntTopRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) m) :
    intRelToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E)) (subspaceSubcomplex _ (diskSphereSet (EuclideanSpace ℝ (Fin r)) E)) m
        (intDiskSphereRelEquiv E hnorm m (intDiskBundleRelEquiv E hnorm m u)) =
      intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ m
        (intRelToAbs (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)) (subspaceSubcomplex _ (nonzeroSet _ E)) m u) := by
  rw [intDiskSphereRelEquiv_apply, intDiskBundleRelEquiv_apply, intRelToAbs_topMap, intTopCohomologyMap_id_rg (fun _ => rfl)]
  exact intRelToAbs_topMap (A := diskNonzeroSet _ E) (B := nonzeroSet _ E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m u

private lemma intRelToAbs_diskSphere_step2 (O : OrientedVectorBundle r E) (k : ℕ) (x : IntTopCohomology B k) :
    intTopCohomologyMap (zeroSectionMap (EuclideanSpace ℝ (Fin r)) E) (k + r)
        (intRelToAbs (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)) (subspaceSubcomplex _ (nonzeroSet _ E)) (k + r) (intThomCupEquiv O k x)) =
      intGysinCup r E O k x := by
  have hth : intThomCupEquiv O k x = intCupRelRight (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)) (subspaceSubcomplex _ (nonzeroSet _ E))
      (intTopCohomologyMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩ k x) (intThomClassGen O) := by
    simp only [intThomCupEquiv, intThomCupEquivGen, LinearEquiv.ofBijective_apply, intThomCupMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hproj : intTopCohomologyMap (zeroSectionMap (EuclideanSpace ℝ (Fin r)) E) k (intTopCohomologyMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩ k x) = x :=
    (intTopCohomologyMap_comp_eq_rg (h := ContinuousMap.id B) (fun _ => rfl) k x).trans (intTopCohomologyMap_id_rg (fun _ => rfl) k x)
  rw [hth, intRelToAbs_cupRelRight, intTopCohomologyMap_cup, hproj]; rfl

lemma intRelToAbs_diskSphereThomEquiv (O : OrientedVectorBundle r E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖)) (k : ℕ) (x : IntTopCohomology B k) :
    intRelToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E)) (subspaceSubcomplex _ (diskSphereSet (EuclideanSpace ℝ (Fin r)) E)) (k + r)
        (intDiskSphereThomEquiv r E O hnorm k x) = intDiskBundleProjEquiv r E (k + r) (intGysinCup r E O k x) := by
  apply (intDiskBundleProjEquiv r E (k + r)).symm.injective; rw [LinearEquiv.symm_apply_apply]
  show intTopCohomologyMap (diskBundleZero r E) (k + r) (intRelToAbs _ _ (k + r) (intDiskSphereRelEquiv E hnorm (k + r) (intDiskBundleRelEquiv E hnorm (k + r) (intThomCupEquiv O k x)))) = intGysinCup r E O k x
  rw [intRelToAbs_diskSphere_step1, intTopCohomologyMap_comp_eq_rg (h := zeroSectionMap (EuclideanSpace ℝ (Fin r)) E) (fun _ => rfl)]
  exact intRelToAbs_diskSphere_step2 r E O k x

theorem intGysinPullback_injective_of_lt (O : OrientedVectorBundle r E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖)) {m : ℕ} (hm : m < r) :
    Function.Injective (intGysinPullback r E m) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hmem : intDiskBundleProjEquiv r E m x ∈ LinearMap.ker (intCohomologyMap (subspaceSubcomplex _ (diskSphereSet _ E)).ι m) := by
    rw [LinearMap.mem_ker, ← intSphereSubcomplexEquiv_pullback, hx, map_zero]
  rw [intPairLES_exact_abs] at hmem; rcases hmem with ⟨u, hu⟩
  have hsub : Subsingleton (IntTopRelCohomology (DiskBundle _ E) (diskSphereSet _ E) m) :=
    ((intDiskBundleRelEquiv E hnorm m).trans (intDiskSphereRelEquiv E hnorm m)).toEquiv.subsingleton_congr.mp (intThom_relCohomology_lt_subsingleton O hm)
  rw [Subsingleton.elim u 0, map_zero] at hu; exact (intDiskBundleProjEquiv r E m).injective (hu.symm.trans (map_zero _).symm)

theorem intGysinPullback_bijective_of_lt_pred (O : OrientedVectorBundle r E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖)) {m : ℕ} (hm : m + 1 < r) :
    Function.Bijective (intGysinPullback r E m) := by
  refine ⟨intGysinPullback_injective_of_lt r E O hnorm (Nat.lt_of_succ_lt hm), fun y => ?_⟩
  have hsub : Subsingleton (IntTopRelCohomology (DiskBundle _ E) (diskSphereSet _ E) (m + 1)) :=
    ((intDiskBundleRelEquiv E hnorm (m + 1)).trans (intDiskSphereRelEquiv E hnorm (m + 1))).toEquiv.subsingleton_congr.mp (intThom_relCohomology_lt_subsingleton O hm)
  have hmem : intSphereSubcomplexEquiv r E m y ∈ LinearMap.ker (intCoboundaryConnect _ _ m) := Subsingleton.elim _ 0
  rw [intPairLES_exact_sub] at hmem; rcases hmem with ⟨z, hz⟩
  refine ⟨(intDiskBundleProjEquiv r E m).symm z, (intSphereSubcomplexEquiv r E m).injective ?_⟩
  rw [intSphereSubcomplexEquiv_pullback, LinearEquiv.apply_symm_apply, hz]

end OrientedGysinSeq

section PositiveRankIntGysin

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  (r' : ℕ) (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (r' + 1))) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin (r' + 1))) E]

/-- Integral Gysin pushforward `δ : H^{k + r'}(S(E); ℤ) →ₗ[ℤ] H^k(B; ℤ)` for rank `r' + 1`. -/
def intGysinPush (O : OrientedVectorBundle (r' + 1) E)
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖)) (k : ℕ) :
    IntTopCohomology (SphereBundle (EuclideanSpace ℝ (Fin (r' + 1))) E) (k + r') →ₗ[ℤ] IntTopCohomology B k :=
  (intDiskSphereThomEquiv (r' + 1) E O hnorm k).symm.toLinearMap.comp <|
    (intCoboundaryConnect (topSSet (DiskBundle _ E)) (subspaceSubcomplex _ (diskSphereSet _ E)) (k + r')).comp
      (intSphereSubcomplexEquiv (r' + 1) E (k + r')).toLinearMap

theorem intGysin_exact_at_base (O : OrientedVectorBundle (r' + 1) E)
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖)) (k : ℕ) :
    LinearMap.ker (intGysinPullback (r' + 1) E (k + (r' + 1))) = LinearMap.range (intGysinCup (r' + 1) E O k) := by
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hy
    have hmem : intDiskBundleProjEquiv (r' + 1) E (k + (r' + 1)) y ∈ LinearMap.ker (intCohomologyMap (subspaceSubcomplex _ (diskSphereSet _ E)).ι (k + (r' + 1))) := by
      rw [LinearMap.mem_ker, ← intSphereSubcomplexEquiv_pullback, hy, map_zero]
    rw [intPairLES_exact_abs] at hmem; rcases hmem with ⟨u, hu⟩
    refine ⟨(intDiskSphereThomEquiv (r' + 1) E O hnorm k).symm u, (intDiskBundleProjEquiv (r' + 1) E (k + (r' + 1))).injective ?_⟩
    rw [← intRelToAbs_diskSphereThomEquiv (r' + 1) E O hnorm k, LinearEquiv.apply_symm_apply, hu]
  · rintro ⟨x, rfl⟩
    apply (intSphereSubcomplexEquiv (r' + 1) E (k + (r' + 1))).injective
    rw [map_zero, intSphereSubcomplexEquiv_pullback, ← intRelToAbs_diskSphereThomEquiv (r' + 1) E O hnorm k x]
    exact LinearMap.mem_ker.mp ((intPairLES_exact_abs _ _ (k + (r' + 1))).symm ▸ ⟨_, rfl⟩)

theorem intGysin_exact_at_sphere (O : OrientedVectorBundle (r' + 1) E)
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖)) (k : ℕ) :
    LinearMap.ker (intGysinPush r' E O hnorm k) = LinearMap.range (intGysinPullback (r' + 1) E (k + r')) := by
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range, intGysinPush, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]
  change intSphereSubcomplexEquiv (r' + 1) E (k + r') y ∈ LinearMap.ker (intCoboundaryConnect _ _ (k + r')) ↔ _
  rw [intPairLES_exact_sub, LinearMap.mem_range]; constructor
  · rintro ⟨z, hz⟩; refine ⟨(intDiskBundleProjEquiv (r' + 1) E (k + r')).symm z, (intSphereSubcomplexEquiv (r' + 1) E (k + r')).injective ?_⟩
    rw [intSphereSubcomplexEquiv_pullback, LinearEquiv.apply_symm_apply, hz]
  · rintro ⟨x, rfl⟩; exact ⟨intDiskBundleProjEquiv (r' + 1) E (k + r') x, (intSphereSubcomplexEquiv_pullback _ E _ x).symm⟩

theorem intGysin_exact_at_cup (O : OrientedVectorBundle (r' + 1) E)
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖)) (k : ℕ) :
    LinearMap.ker (intGysinCup (r' + 1) E O k) = LinearMap.range (intGysinPush r' E O hnorm k) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  have hiff : intGysinCup (r' + 1) E O k x = 0 ↔ intDiskSphereThomEquiv (r' + 1) E O hnorm k x ∈ LinearMap.ker (intRelToAbs _ _ (k + r' + 1)) := by
    rw [LinearMap.mem_ker]; change intGysinCup (r' + 1) E O k x = 0 ↔ intRelToAbs _ _ (k + (r' + 1)) (intDiskSphereThomEquiv (r' + 1) E O hnorm k x) = 0
    rw [intRelToAbs_diskSphereThomEquiv, LinearEquiv.map_eq_zero_iff]
  rw [hiff, intPairLES_exact_rel, LinearMap.mem_range]; constructor
  · rintro ⟨z, hz⟩; refine ⟨(intSphereSubcomplexEquiv (r' + 1) E (k + r')).symm z, ?_⟩
    simp only [intGysinPush, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hz, LinearEquiv.symm_apply_apply]
  · rintro ⟨y, rfl⟩; exact ⟨intSphereSubcomplexEquiv (r' + 1) E (k + r') y, ((intDiskSphereThomEquiv (r' + 1) E O hnorm k).apply_symm_apply _).symm⟩

theorem ratTensorGysin_exact_at_base (O : OrientedVectorBundle (r' + 1) E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖)) (k : ℕ) :
    LinearMap.ker (mapRatTensorMod (intGysinPullback (r' + 1) E (k + (r' + 1)))) = LinearMap.range (mapRatTensorMod (intGysinCup (r' + 1) E O k)) :=
  mapRatTensorMod_exact _ _ (intGysin_exact_at_base r' E O hnorm k)

theorem ratTensorGysin_exact_at_sphere (O : OrientedVectorBundle (r' + 1) E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖)) (k : ℕ) :
    LinearMap.ker (mapRatTensorMod (intGysinPush r' E O hnorm k)) = LinearMap.range (mapRatTensorMod (intGysinPullback (r' + 1) E (k + r'))) :=
  mapRatTensorMod_exact _ _ (intGysin_exact_at_sphere r' E O hnorm k)

theorem ratTensorGysin_exact_at_cup (O : OrientedVectorBundle (r' + 1) E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖p.2‖)) (k : ℕ) :
    LinearMap.ker (mapRatTensorMod (intGysinCup (r' + 1) E O k)) = LinearMap.range (mapRatTensorMod (intGysinPush r' E O hnorm k)) :=
  mapRatTensorMod_exact _ _ (intGysin_exact_at_cup r' E O hnorm k)

end PositiveRankIntGysin

/-! ### 3. Odd-Rank Euler Class 2-Torsion and Sanity Check -/

/-- **Odd-Rank Euler Class 2-Torsion:** `2 • e(E, O) = 0` in `H^r(B; ℤ)` for odd `r`. -/
theorem two_smul_eulerClass_of_odd {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ} (hodd : Odd r) {E : B → Type}
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] (O : OrientedVectorBundle r E) :
    (2 : ℤ) • eulerClass O = 0 := by
  let F := EuclideanSpace ℝ (Fin r)
  let Oneg : OrientedVectorBundle r E :=
    { ori := fun b => -(O.ori b)
      local_compat := fun b₀ => by
        obtain ⟨t, ht, s, hb₀, hs, hc⟩ := O.local_compat b₀
        refine ⟨t, ht, -s, hb₀, hs.elim (fun h => Or.inr (by rw [h])) (fun h => Or.inl (by rw [h]; norm_num)), fun b hb => ?_⟩
        rw [hc b hb, neg_smul]; rfl }
  let negMap : C(Bundle.TotalSpace F E, Bundle.TotalSpace F E) :=
    ⟨fun p => Bundle.TotalSpace.mk' F p.1 (-p.2), (continuous_bundle_smul E (continuous_const (y := (-1 : ℝ))) continuous_id).congr fun p => Bundle.TotalSpace.ext rfl (heq_of_eq (neg_one_smul ℝ p.2))⟩
  let negFib (b : B) : C(E b, E b) := ⟨fun v => -v, continuous_neg⟩
  have hMdet : (-(1 : Matrix (Fin r) (Fin r) ℝ)).det = -1 := by rw [Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]; exact hodd.neg_one_pow
  have hneg_std : intTopRelCohomologyMap (A := finNonzero r) (B := finNonzero r) ⟨fun v => -v, continuous_neg⟩ (fun _ hv => neg_ne_zero.mpr hv) r (intStdThomClass r) = -intStdThomClass r := by
    have href := reflection_intStdThomClass (-(1 : Matrix (Fin r) (Fin r) ℝ)) hMdet
    have hf : (⟨fun v : Fin r → ℝ => -v, continuous_neg⟩ : C(Fin r → ℝ, Fin r → ℝ)) = matMulVecCont (-(1 : Matrix (Fin r) (Fin r) ℝ)) :=
      ContinuousMap.ext fun v => funext fun i => by simp [matMulVecCont, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hcongr : intTopRelCohomologyMap (A := finNonzero r) (B := finNonzero r) ⟨fun v => -v, continuous_neg⟩ (fun _ hv => neg_ne_zero.mpr hv) r (intStdThomClass r) =
        intTopRelCohomologyMap (matMulVecCont (-(1 : Matrix (Fin r) (Fin r) ℝ))) (matMulVec_mapsTo_finNonzero (by rw [hMdet]; norm_num)) r (intStdThomClass r) :=
      Quotient.inductionOn' (intStdThomClass r) fun α => congrArg (intRelCohomologyMk _ _ r) (Subtype.ext (funext fun σ =>
        congrArg α.1 (((TopCat.of (Fin r → ℝ)).toSSetObjEquiv _).injective (ContinuousMap.ext fun t => congrFun (congrArg DFunLike.coe hf) _))))
    exact hcongr.trans href
  have hori : ∀ b : B, intTopRelCohomologyMap (negFib b) (fun _ hv => neg_ne_zero.mpr hv) r (O.ori b) = Oneg.ori b := fun b => by
    obtain ⟨t, ht, s, hb, _, hcompat⟩ := O.local_compat b
    change _ = -(O.ori b); rw [hcompat b hb]
    let f_t : C(E b, Fin r → ℝ) := ⟨fun v => eucEquivFin r (t (Bundle.TotalSpace.mk' F b v)).2,
      (eucEquivFin r).continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [t.mem_source]; exact hb))⟩
    have hf_nz : Set.MapsTo f_t {v | v ≠ 0} (finNonzero r) := fun v hv => by
      change eucEquivFin r (t (Bundle.TotalSpace.mk' F b v)).2 ≠ 0
      rw [← eucEquivFin_nonzero r, ← t.linearEquivAt_apply (R := ℝ) b hb v]; exact (t.linearEquivAt ℝ b hb).map_ne_zero_iff.mpr hv
    have hf_neg : ∀ v : E b, f_t (negFib b v) = -(f_t v) := fun v => by
      change eucEquivFin r (t (Bundle.TotalSpace.mk' F b (-v))).2 = -(eucEquivFin r (t (Bundle.TotalSpace.mk' F b v)).2)
      rw [← t.linearEquivAt_apply (R := ℝ) b hb (-v), map_neg, t.linearEquivAt_apply (R := ℝ) b hb v]; rfl
    let nzEb : Set (E b) := {v | v ≠ 0}
    have hstep : intTopRelCohomologyMap (A := nzEb) (B := nzEb) (negFib b) (fun _ hv => neg_ne_zero.mpr hv) r
        (intTopRelCohomologyMap (A := nzEb) (B := finNonzero r) f_t hf_nz r (intStdThomClass r)) =
        -(intTopRelCohomologyMap (A := nzEb) (B := finNonzero r) f_t hf_nz r (intStdThomClass r)) :=
      (intTopRelCohomologyMap_comp_eq_rg (A := nzEb) (B := nzEb) (C := finNonzero r) (f := negFib b) (g := f_t)
        (h := (⟨fun w => -w, continuous_neg⟩ : C(Fin r → ℝ, Fin r → ℝ)).comp f_t) (hf := fun _ hv => neg_ne_zero.mpr hv) (hg := hf_nz) (hh := fun _ hv => neg_ne_zero.mpr (hf_nz hv)) hf_neg r (intStdThomClass r)).trans <|
        ((intTopRelCohomologyMap_comp_eq_rg (A := nzEb) (B := finNonzero r) (C := finNonzero r) (f := f_t) (g := ⟨fun w => -w, continuous_neg⟩)
          (h := (⟨fun w => -w, continuous_neg⟩ : C(Fin r → ℝ, Fin r → ℝ)).comp f_t) (hf := hf_nz) (hg := fun _ hv => neg_ne_zero.mpr hv) (hh := fun _ hv => neg_ne_zero.mpr (hf_nz hv)) (fun _ => rfl) r (intStdThomClass r)).symm.trans
          (by rw [hneg_std, map_neg]))
    exact (map_smul _ s _).trans ((congrArg (s • ·) hstep).trans (smul_neg s _))
  have hthom : intTopRelCohomologyMap (A := nonzeroSet F E) (B := nonzeroSet F E) negMap (fun _ hv => neg_ne_zero.mpr hv) r (intThomClassGen O) = -intThomClassGen O := by
    rw [intThomClassGen_pullback O Oneg (ContinuousMap.id B) negMap (fun _ hv => neg_ne_zero.mpr hv) negFib (fun _ _ => rfl) (fun _ _ hv => neg_ne_zero.mpr hv) hori]
    exact (intThomClassGen_unique Oneg (-intThomClassGen O) fun b => by rw [map_neg, intThomClassGen_fiber]).symm
  have he : eulerClass O = -eulerClass O := by
    unfold eulerClass eulerClassGen
    have hcomp := intTopCohomologyMap_comp_eq_rg (f := zeroSectionMap F E) (g := negMap) (h := zeroSectionMap F E)
      (fun b => Bundle.TotalSpace.ext rfl (heq_of_eq (neg_zero : -(0 : E b) = 0))) r
      (intRelToAbs (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E)) r (intThomClassGen O))
    have hnat := intRelToAbs_natural (topSSetMap negMap) (A₁ := subspaceSubcomplex _ (nonzeroSet F E)) (A₂ := subspaceSubcomplex _ (nonzeroSet F E))
      (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact neg_ne_zero.mpr (hσ ⟨t, rfl⟩)) r (intThomClassGen O)
    calc intTopCohomologyMap (zeroSectionMap F E) r (intRelToAbs (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E)) r (intThomClassGen O))
        = intTopCohomologyMap (zeroSectionMap F E) r (intTopCohomologyMap negMap r (intRelToAbs (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E)) r (intThomClassGen O))) := hcomp.symm
      _ = intTopCohomologyMap (zeroSectionMap F E) r (intRelToAbs (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E)) r
            (intTopRelCohomologyMap (A := nonzeroSet F E) (B := nonzeroSet F E) negMap (fun _ hv => neg_ne_zero.mpr hv) r (intThomClassGen O))) :=
            congrArg (intTopCohomologyMap (zeroSectionMap F E) r) hnat
      _ = -intTopCohomologyMap (zeroSectionMap F E) r (intRelToAbs (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E)) r (intThomClassGen O)) := by rw [hthom, map_neg, map_neg]
  rw [two_zsmul]; exact add_eq_zero_iff_eq_neg.mpr he

lemma mapRatTensorMod_intGysinCup_eq_zero_of_odd {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ} (hodd : Odd r) {E : B → Type}
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] (O : OrientedVectorBundle r E) (m : ℕ) :
    mapRatTensorMod (intGysinCup r E O m) = 0 := by
  refine LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun q α => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  change q ⊗ₜ[ℤ] intCup (topSSet B) α (eulerClass O) = 0
  have h2 : (2 : ℤ) • intCup (topSSet B) α (eulerClass O) = 0 := by rw [← map_zsmul, two_smul_eulerClass_of_odd hodd O, map_zero]
  calc q ⊗ₜ[ℤ] intCup (topSSet B) α (eulerClass O) = ((2 : ℤ) • (q / 2)) ⊗ₜ[ℤ] intCup (topSSet B) α (eulerClass O) := by congr 1; rw [zsmul_eq_mul]; ring
    _ = (q / 2) ⊗ₜ[ℤ] ((2 : ℤ) • intCup (topSSet B) α (eulerClass O)) := tmul_zsmul_rat 2 _ _
    _ = 0 := by rw [h2, TensorProduct.tmul_zero]

/-- Concrete non-vacuous sanity check: `ℚ ⊗_ℤ H^0(PUnit; ℤ) ≃ₗ[ℚ] H^0(PUnit; ℚ)` and `2 • e(ℝ^3 → pt) = 0`. -/
theorem rationalGysin_sanity :
    Function.Bijective (intTensorRatToRat (topSSet PUnit.{1}) 0) ∧ (2 : ℤ) • eulerClass (trivialBundleOrientation 3) = 0 :=
  ⟨intTensorRatToRat_bijective (topSSet PUnit.{1}) 0 (Module.Finite.equiv intTopHomologyPUnitZeroEquiv.symm) (Or.inl rfl),
   two_smul_eulerClass_of_odd ⟨1, rfl⟩ (trivialBundleOrientation 3)⟩

end SymmetryPhysics.Topology.GeometricBordism.RationalTopology
