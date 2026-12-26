/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPRealProj
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPGysin
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.OrientedGrDuality
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.QuatProjCohomology
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.HalfSmashIntHomology

/-!
# Odd-Primary Cohomology of `Gr̃_k(ℝ^N)` and `ℍℙ^n`

Computes the low-degree mod-`p` cohomology of oriented Grassmannians `Gr̃_k(ℝ^N)` and
quaternionic projective spaces `ℍℙ^n`:

1. **Mod-`p` Gysin rank-nullity induction (`orientedGr_modP_finrank_ge_five`):** for every odd
   prime `p`, `k ≥ 5`, and `N ≥ k + 6`, `finrank (ZMod p) H^d(Gr̃_k(ℝ^N); 𝔽_p)` equals
   `(1, 0, 0, 0, 1, 0)` for `d = 0..5`, yielding `orientedGr_modP_zero_equiv` and
   `orientedGr_modP_vanish`.
2. **Canonical quaternionic orientation (`tautQuatLineOrientation`):** left multiplication by any
   nonzero quaternion has positive determinant `‖q‖⁴ > 0`, orienting `TautQuatLineFiber n`.
3. **Mod-`p` cohomology of `ℍℙ^n` (`quatProj_modP_vanish`, `quatProj_modP_zero_equiv`):**
   for every prime `p` and `n : ℕ`, `H^0(ℍℙ^n; 𝔽_p) ≃ₗ ZMod p` and `H^m(ℍℙ^n; 𝔽_p) = 0`
   whenever `m % 4 ≠ 0` or `4 * n < m`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical Quaternion

namespace SymmetryPhysics.Topology.GeometricBordism.ModPTopology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.HalfSmashIntHomology
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.QuatProj
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Linear-Algebra Helpers and Mod-`p` Cohomology of Path-Connected Spaces -/

section Helpers

/-- Pullback equivalence induced by a homeomorphism on `ModPTopCohomology`. -/
def modPTopCohEquivOfHomeo (p : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (d : ℕ) : ModPTopCohomology p Y d ≃ₗ[ZMod p] ModPTopCohomology p X d where
  toFun := modPTopCohomologyMap p ⟨e, e.continuous⟩ d
  invFun := modPTopCohomologyMap p ⟨e.symm, e.symm.continuous⟩ d
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p _ d) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Y).toSSetObjEquiv (op ⦋d⦌)).injective (ContinuousMap.ext fun _ => e.apply_symm_apply _))))
  right_inv x := Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p _ d) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of X).toSSetObjEquiv (op ⦋d⦌)).injective (ContinuousMap.ext fun _ => e.symm_apply_apply _))))

/-- `H^0(X; 𝔽_p) ≃ₗ[ZMod p] ZMod p` for any path-connected space `X` with basepoint `x₀`, sending
`modPCohomologyOne` to `1`. -/
def modPTopCohomology_zero_equiv_of_joined (p : ℕ) [Fact (Nat.Prime p)] {X : Type} [TopologicalSpace X]
    (x₀ : X) (hJ : ∀ x : X, Joined x₀ x) : ModPTopCohomology p X 0 ≃ₗ[ZMod p] ZMod p := by
  let σ₀ : (topSSet X) _⦋0⦌ := ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => x₀, continuous_const⟩
  refine LinearEquiv.ofLinearMap
    (Submodule.liftQ _ { toFun := fun α => α.1 σ₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } (by simp [modPCoboundaries]))
    (LinearMap.toSpanSingleton (ZMod p) _ (modPCohomologyOne p (topSSet X)))
    (LinearMap.ext fun c => by change c * (1 : ZMod p) = c; rw [mul_one])
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p _ 0) (Subtype.ext (funext fun σ => ?_)))
  let pt : X := ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplex.vertex 0)
  obtain ⟨γ⟩ := hJ pt
  let τ : (topSSet X) _⦋1⦌ := ((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨fun t => γ ⟨t.1 1, t.2.1 1, by have := t.2.2; rw [Fin.sum_univ_two] at this; linarith [t.2.1 0]⟩,
     γ.continuous.comp (Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _)⟩
  have h0 : modPCoboundary p _ 0 α.1 τ = 0 := congrFun α.2 τ
  rw [modPCoboundary_apply, Fin.sum_univ_two] at h0; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, one_mul] at h0
  have hsucc : ∀ (i : Fin 2) (u : stdSimplex ℝ (Fin 1)), (stdSimplex.map i.succAbove u).1 i = 0 := fun i u => by
    change FunOnFinite.linearMap ℝ ℝ i.succAbove u.1 i = 0; rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.mp hj).2 (Fin.succAbove_ne i j)
  have hd0 : (topSSet X).δ 0 τ = σ := ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun u => by
    rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
    have hs : (stdSimplex.map (0 : Fin 2).succAbove u).1 1 = 1 := by have hsum := (stdSimplex.map (0 : Fin 2).succAbove u).2.2; rw [Fin.sum_univ_two, hsucc 0 u] at hsum; linarith
    have hu : u = stdSimplex.vertex 0 := Subtype.ext (funext fun i => by fin_cases i; simpa [Fin.sum_univ_one] using u.2.2)
    exact (congrArg γ (Subtype.ext hs)).trans (γ.target.trans (by rw [hu])))
  have hd1 : (topSSet X).δ 1 τ = σ₀ := ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun u => by
    rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]; exact (congrArg γ (Subtype.ext (hsucc 1 u))).trans γ.source)
  rw [hd0, hd1] at h0; change α.1 σ₀ * (1 : ZMod p) = α.1 σ; rw [mul_one]; exact (add_neg_eq_zero.mp h0).symm

lemma modPTopCohomology_zero_equiv_of_joined_one (p : ℕ) [Fact (Nat.Prime p)] {X : Type} [TopologicalSpace X]
    (x₀ : X) (hJ : ∀ x : X, Joined x₀ x) :
    modPTopCohomology_zero_equiv_of_joined p x₀ hJ (modPCohomologyOne p (topSSet X)) = 1 := rfl

private lemma finrank_middle_of_exact_ses_modP {p : ℕ} [Fact (Nat.Prime p)]
    {A B C : Type*} [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
    [AddCommGroup C] [Module (ZMod p) C] [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B]
    [FiniteDimensional (ZMod p) C] (f : A →ₗ[ZMod p] B) (g : B →ₗ[ZMod p] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : LinearMap.ker g = LinearMap.range f) :
    Module.finrank (ZMod p) B = Module.finrank (ZMod p) A + Module.finrank (ZMod p) C := by
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hrg : Module.finrank (ZMod p) (LinearMap.range g) = Module.finrank (ZMod p) C := by rw [LinearMap.range_eq_top.mpr hg, finrank_top]
  have hker : Module.finrank (ZMod p) (LinearMap.ker g) = Module.finrank (ZMod p) A := by rw [hex]; exact LinearMap.finrank_range_of_inj hf
  omega

private lemma finrank_zero_of_exact_between_zeros_modP {p : ℕ} [Fact (Nat.Prime p)]
    {A B C : Type*} [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
    [AddCommGroup C] [Module (ZMod p) C] [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B]
    [FiniteDimensional (ZMod p) C] (f : A →ₗ[ZMod p] B) (g : B →ₗ[ZMod p] C)
    (hex : LinearMap.ker g = LinearMap.range f) (hA : Module.finrank (ZMod p) A = 0) (hC : Module.finrank (ZMod p) C = 0) :
    Module.finrank (ZMod p) B = 0 := by
  have : Subsingleton A := Module.finrank_zero_iff.mp hA; have : Subsingleton C := Module.finrank_zero_iff.mp hC
  have h1 : LinearMap.ker g = ⊤ := eq_top_iff.mpr fun x _ => Subsingleton.elim (g x) 0
  have h2 : LinearMap.range f = ⊥ := eq_bot_iff.mpr fun _ ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero]; rfl
  rw [h1, h2] at hex
  have : Subsingleton B := subsingleton_of_forall_eq 0 fun x => (Submodule.mem_bot (ZMod p)).mp (hex ▸ trivial)
  exact Module.finrank_zero_of_subsingleton

private lemma finrank_eq_of_exact_between_zeros_modP {p : ℕ} [Fact (Nat.Prime p)]
    {A B C D : Type*} [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
    [AddCommGroup C] [Module (ZMod p) C] [AddCommGroup D] [Module (ZMod p) D]
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) C] [FiniteDimensional (ZMod p) D]
    (f : A →ₗ[ZMod p] B) (g : B →ₗ[ZMod p] C) (h : C →ₗ[ZMod p] D)
    (hex1 : LinearMap.ker g = LinearMap.range f) (hex2 : LinearMap.ker h = LinearMap.range g)
    (hA : Module.finrank (ZMod p) A = 0) (hD : Module.finrank (ZMod p) D = 0) :
    Module.finrank (ZMod p) B = Module.finrank (ZMod p) C := by
  have : Subsingleton A := Module.finrank_zero_iff.mp hA; have : Subsingleton D := Module.finrank_zero_iff.mp hD
  have hginj : Function.Injective g := LinearMap.ker_eq_bot.mp (hex1.trans (eq_bot_iff.mpr fun _ ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero]; rfl))
  have hgsurj : Function.Surjective g := LinearMap.range_eq_top.mp (hex2.symm.trans (eq_top_iff.mpr fun c _ => Subsingleton.elim (h c) 0))
  exact (LinearEquiv.ofBijective g ⟨hginj, hgsurj⟩).finrank_eq

private lemma finiteDimensional_modP_orientedGr (p : ℕ) [Fact (Nat.Prime p)] {k N : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    FiniteDimensional (ZMod p) (ModPTopCohomology p (orientedStructure k N).B d) :=
  finiteDimensional_modPCohomology_of_intHomology p (topSSet (OrientedGrassmannian k N)) d
    (orientedGr_intHomology_finite hk d) (Or.inr (orientedGr_intHomology_finite hk (d - 1)))

private lemma finiteDimensional_modP_orientedSphere (p : ℕ) [Fact (Nat.Prime p)] {k N : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    FiniteDimensional (ZMod p) (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) d) :=
  finiteDimensional_modPCohomology_of_intHomology p _ d
    (orientedSphereBundle_intHomology_finite hk d) (Or.inr (orientedSphereBundle_intHomology_finite hk (d - 1)))

end Helpers

/-! ### 2. Odd-Primary Mod-`p` Gysin Induction for `H^{≤5}(Gr̃_k(ℝ^N); 𝔽_p)` -/

section ModPBSOInduction

variable (p : ℕ) [Fact (Nat.Prime p)]

abbrev bsoModPBetti (k N d : ℕ) : ℕ :=
  Module.finrank (ZMod p) (ModPTopCohomology p (orientedStructure k N).B d)

private def orientedGysinSphereEquiv_modP {k N : ℕ} (hk : 2 ≤ k) (hkN : k < N) {d : ℕ} (hd : d < N - k) :
    ModPTopCohomology p (OrientedGrassmannian (k - 1) N) d ≃ₗ[ZMod p]
      ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) d := by
  have : CompactSpace (orientedStructure (N - k + 1) N).B := instCompactSpaceOrientedGrassmannian (N - k + 1) N
  have hpull := modPGysinPullback_bijective_of_lt_pred p (N - k + 1) (orientedStructure (N - k + 1) N).tautBundle
    (orientedTautOrientation (N - k + 1) N) (orientedStructure (N - k + 1) N).continuous_norm (by omega : d + 1 < N - k + 1)
  let e1 : ModPTopCohomology p (OrientedGrassmannian (k - 1) N) d ≃ₗ[ZMod p] ModPTopCohomology p (OrientedGrassmannian (N - k + 1) N) d := by
    have hsub : N - (k - 1) = N - k + 1 := by omega
    exact hsub ▸ (modPTopCohEquivOfHomeo p (orientedGrPerpHomeo (m := k - 1) (N := N) (by omega) (by omega)) d).symm
  exact e1.trans ((LinearEquiv.ofBijective _ hpull).trans (modPTopCohEquivOfHomeo p (orientedSphereBundleDualHomeo hk hkN) d))

private lemma orientedGysin_sphere_finrank_modP {k N : ℕ} (hk : 2 ≤ k) (hkN : k < N) {d : ℕ} (hd : d < N - k) :
    Module.finrank (ZMod p) (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) d) =
      bsoModPBetti p (k - 1) N d :=
  (orientedGysinSphereEquiv_modP p hk hkN hd).symm.finrank_eq

private lemma bsoModPBetti_zero_pos {k N : ℕ} (hk : 1 ≤ k) (hkN : k < N) : 1 ≤ bsoModPBetti p k N 0 := by
  have : FiniteDimensional (ZMod p) (ModPTopCohomology p (orientedStructure k N).B 0) :=
    finiteDimensional_modP_orientedGr p hk 0
  let F : Stiefel k N := ⟨fun i j => if i.1 = j.1 then 1 else 0, by
    ext a b
    change (∑ i : Fin N, (if i.1 = a.1 then (1 : ℝ) else 0) * (if i.1 = b.1 then 1 else 0)) = if a = b then 1 else 0
    rw [Finset.sum_eq_single ⟨a.1, lt_trans a.2 hkN⟩]
    · simp [Fin.ext_iff]
    · intro i _ hi; have : i.1 ≠ a.1 := fun h => hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h⟩
  have hone : modPCohomologyOne p (topSSet (OrientedGrassmannian k N)) ≠ 0 := fun h0 => by
    have hc : modPCochainOne p (topSSet (OrientedGrassmannian k N)) = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0)
    let σ₀ : (topSSet (OrientedGrassmannian k N)) _⦋0⦌ :=
      ((TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => Quotient.mk _ F, continuous_const⟩
    exact one_ne_zero (congrFun hc σ₀)
  exact Nat.pos_of_ne_zero fun h0 => hone (Subsingleton.elim (α := ModPTopCohomology p (orientedStructure k N).B 0)
    (h := Module.finrank_zero_iff.mp h0) _ 0)

private lemma bsoModPBetti_one {N : ℕ} (hN : 7 ≤ N) :
    bsoModPBetti p 1 N 0 = 1 ∧ (∀ d, 1 ≤ d → d ≤ 5 → bsoModPBetti p 1 N d = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have e : OrientedGrassmannian 1 (m + 1) ≃ₜ SmoothSphere m := orientedGrassmannianOneHomeomorphSphere m
  have h0 : bsoModPBetti p 1 (m + 1) 0 = 1 := by
    let e0 : ModPTopCohomology p (OrientedGrassmannian 1 (m + 1)) 0 ≃ₗ[ZMod p] ZMod p :=
      (modPTopCohEquivOfHomeo p e 0).symm.trans
        (modPTopCohomology_zero_equiv_of_joined p (smoothSphereBasepoint m)
          (smoothSphere_joined (by omega) (smoothSphereBasepoint m)))
    change Module.finrank (ZMod p) (ModPTopCohomology p (OrientedGrassmannian 1 (m + 1)) 0) = 1
    rw [e0.finrank_eq, Module.finrank_self]
  refine ⟨h0, fun d hd1 hd5 => ?_⟩
  have hS : Subsingleton (ModPTopCohomology p (SmoothSphere m) d) :=
    modPTopCohomology_smoothSphere_ne_subsingleton p m (by omega) (by omega) (by omega)
  have hG : Subsingleton (ModPTopCohomology p (orientedStructure 1 (m + 1)).B d) :=
    (modPTopCohEquivOfHomeo p e d).toEquiv.subsingleton_congr.mp hS
  exact Module.finrank_zero_of_subsingleton

private lemma bsoModPBetti_odd_step (hp2 : p ≠ 2) {r' N : ℕ} (hr : 1 ≤ r') (hodd : Odd (r' + 1)) (hN : r' + 1 + 6 ≤ N)
    {d : ℕ} (hd : d ≤ 5) :
    (d < r' → bsoModPBetti p (r' + 1) N d = bsoModPBetti p r' N d) ∧
    (r' ≤ d → bsoModPBetti p (r' + 1) N d + bsoModPBetti p (r' + 1) N (d - r') = bsoModPBetti p r' N d) := by
  have : CompactSpace (orientedStructure (r' + 1) N).B := instCompactSpaceOrientedGrassmannian (r' + 1) N
  have := finiteDimensional_modP_orientedGr p (k := r' + 1) (N := N) (by omega) d
  have := finiteDimensional_modP_orientedSphere p (k := r' + 1) (N := N) (by omega) d
  have hs := orientedGysin_sphere_finrank_modP p (k := r' + 1) (N := N) (by omega) (by omega) (d := d) (by omega)
  constructor
  · intro hlt
    have hbij := modPGysinPullback_bijective_of_lt_pred p (r' + 1) (orientedStructure (r' + 1) N).tautBundle
      (orientedTautOrientation (r' + 1) N) (orientedStructure (r' + 1) N).continuous_norm (by omega : d + 1 < r' + 1)
    exact (LinearEquiv.ofBijective _ hbij).finrank_eq.trans hs
  · intro hge
    obtain ⟨j, hj⟩ : ∃ j, d = j + r' := ⟨d - r', by omega⟩
    have := finiteDimensional_modP_orientedGr p (k := r' + 1) (N := N) (by omega) j
    have := finiteDimensional_modP_orientedGr p (k := r' + 1) (N := N) (by omega) (j + r')
    have := finiteDimensional_modP_orientedSphere p (k := r' + 1) (N := N) (by omega) (j + r')
    have hcup0_prev := modPGysinCup_eq_zero_of_odd p (r' + 1) (orientedStructure (r' + 1) N).tautBundle hp2 hodd (orientedTautOrientation (r' + 1) N) j
    have hinj : Function.Injective (modPGysinPullback p (r' + 1) (orientedStructure (r' + 1) N).tautBundle (j + r')) := by
      by_cases hj0 : j = 0
      · subst hj0; exact modPGysinPullback_injective_of_lt p (r' + 1) _ (orientedTautOrientation (r' + 1) N) (orientedStructure (r' + 1) N).continuous_norm (by omega)
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hex := modPGysin_exact_at_base p r' (orientedStructure (r' + 1) N).tautBundle (orientedTautOrientation (r' + 1) N) (orientedStructure (r' + 1) N).continuous_norm j'
        have hc0 := modPGysinCup_eq_zero_of_odd p (r' + 1) (orientedStructure (r' + 1) N).tautBundle hp2 hodd (orientedTautOrientation (r' + 1) N) j'
        have hcast : j' + 1 + r' = j' + (r' + 1) := by omega
        rw [hcast, ← LinearMap.ker_eq_bot, hex, hc0, LinearMap.range_zero]
    have hsurj : Function.Surjective (modPGysinPush p r' (orientedStructure (r' + 1) N).tautBundle (orientedTautOrientation (r' + 1) N) (orientedStructure (r' + 1) N).continuous_norm j) := by
      rw [← LinearMap.range_eq_top, ← modPGysin_exact_at_cup p r' _ (orientedTautOrientation (r' + 1) N) _ j, hcup0_prev, LinearMap.ker_zero]
    have hses := finrank_middle_of_exact_ses_modP _ _ hinj hsurj
      (modPGysin_exact_at_sphere p r' (orientedStructure (r' + 1) N).tautBundle (orientedTautOrientation (r' + 1) N) (orientedStructure (r' + 1) N).continuous_norm j)
    subst hj
    have hs' : Module.finrank (ZMod p) (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin (r' + 1))) (orientedStructure (r' + 1) N).tautBundle) (j + r')) =
        bsoModPBetti p r' N (j + r') := by simpa [Nat.add_sub_cancel] using hs
    have hsub : j + r' - r' = j := by omega
    rw [hsub]; exact hses.symm.trans hs'

private lemma bsoModPBetti_two {N : ℕ} (hN : 8 ≤ N) :
    bsoModPBetti p 2 N 0 = 1 ∧ bsoModPBetti p 2 N 1 = 0 ∧ bsoModPBetti p 2 N 2 = 1 ∧
    bsoModPBetti p 2 N 3 = 0 ∧ bsoModPBetti p 2 N 4 = 1 ∧ bsoModPBetti p 2 N 5 = 0 := by
  have : CompactSpace (orientedStructure 2 N).B := instCompactSpaceOrientedGrassmannian 2 N
  obtain ⟨h10, h1pos⟩ := bsoModPBetti_one p (N := N) (by omega)
  have hs : ∀ d ≤ 5, Module.finrank (ZMod p) (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin 2)) (orientedStructure 2 N).tautBundle) d) =
      bsoModPBetti p 1 N d := fun d hd => orientedGysin_sphere_finrank_modP p (k := 2) (N := N) le_rfl (by omega) (by omega)
  have hfinG : ∀ d, FiniteDimensional (ZMod p) (ModPTopCohomology p (orientedStructure 2 N).B d) := fun d => finiteDimensional_modP_orientedGr p (k := 2) (N := N) (by omega) d
  have hfinS : ∀ d, FiniteDimensional (ZMod p) (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin 2)) (orientedStructure 2 N).tautBundle) d) := fun d => finiteDimensional_modP_orientedSphere p (k := 2) (N := N) (by omega) d
  have hb0 : bsoModPBetti p 2 N 0 = 1 := by
    have := hfinG 0; have := hfinS 0
    have hle := LinearMap.finrank_le_finrank_of_injective (modPGysinPullback_injective_of_lt p 2 (orientedStructure 2 N).tautBundle (orientedTautOrientation 2 N) (orientedStructure 2 N).continuous_norm (by omega : 0 < 2))
    rw [hs 0 (by omega), h10] at hle; exact le_antisymm hle (bsoModPBetti_zero_pos p (k := 2) (N := N) (by omega) (by omega))
  have hb1 : bsoModPBetti p 2 N 1 = 0 := by
    have := hfinG 1; have := hfinS 1
    have hle := LinearMap.finrank_le_finrank_of_injective (modPGysinPullback_injective_of_lt p 2 (orientedStructure 2 N).tautBundle (orientedTautOrientation 2 N) (orientedStructure 2 N).continuous_norm (by omega : 1 < 2))
    rw [hs 1 (by omega), h1pos 1 le_rfl (by omega)] at hle; exact Nat.eq_zero_of_le_zero hle
  have hb_step : ∀ j ≤ 3, bsoModPBetti p 2 N j = bsoModPBetti p 2 N (j + 2) := fun j hj => by
    have := hfinG j; have := hfinG (j + 2); have := hfinS (j + 1); have := hfinS (j + 2)
    exact finrank_eq_of_exact_between_zeros_modP _ _ _
      (modPGysin_exact_at_cup p 1 (orientedStructure 2 N).tautBundle (orientedTautOrientation 2 N) (orientedStructure 2 N).continuous_norm j)
      (modPGysin_exact_at_base p 1 (orientedStructure 2 N).tautBundle (orientedTautOrientation 2 N) (orientedStructure 2 N).continuous_norm j)
      (by rw [hs (j + 1) (by omega), h1pos (j + 1) (by omega) (by omega)])
      (by rw [hs (j + 2) (by omega), h1pos (j + 2) (by omega) (by omega)])
  exact ⟨hb0, hb1, (hb_step 0 (by omega)).symm.trans hb0, (hb_step 1 (by omega)).symm.trans hb1,
    (hb_step 2 (by omega)).symm.trans ((hb_step 0 (by omega)).symm.trans hb0),
    (hb_step 3 (by omega)).symm.trans ((hb_step 1 (by omega)).symm.trans hb1)⟩

private lemma bsoModPBetti_three (hp2 : p ≠ 2) {N : ℕ} (hN : 9 ≤ N) :
    bsoModPBetti p 3 N 0 = 1 ∧ bsoModPBetti p 3 N 1 = 0 ∧ bsoModPBetti p 3 N 2 = 0 ∧
    bsoModPBetti p 3 N 3 = 0 ∧ bsoModPBetti p 3 N 4 = 1 ∧ bsoModPBetti p 3 N 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := bsoModPBetti_two p (N := N) (by omega)
  have s := fun d hd => bsoModPBetti_odd_step p hp2 (r' := 2) (N := N) (by omega) ⟨1, rfl⟩ (by omega) (d := d) hd
  have a0 : bsoModPBetti p 3 N 0 = 1 := ((s 0 (by omega)).1 (by omega)).trans h0
  have a1 : bsoModPBetti p 3 N 1 = 0 := ((s 1 (by omega)).1 (by omega)).trans h1
  have a2 : bsoModPBetti p 3 N 2 = 0 := by have h := (s 2 (by omega)).2 (by omega); norm_num at h; omega
  have a3 : bsoModPBetti p 3 N 3 = 0 := by have h := (s 3 (by omega)).2 (by omega); norm_num at h; omega
  have a4 : bsoModPBetti p 3 N 4 = 1 := by have h := (s 4 (by omega)).2 (by omega); norm_num at h; omega
  have a5 : bsoModPBetti p 3 N 5 = 0 := by have h := (s 5 (by omega)).2 (by omega); norm_num at h; omega
  exact ⟨a0, a1, a2, a3, a4, a5⟩

private lemma bsoModPBetti_four (hp2 : p ≠ 2) {N : ℕ} (hN : 10 ≤ N) :
    bsoModPBetti p 4 N 0 = 1 ∧ bsoModPBetti p 4 N 1 = 0 ∧ bsoModPBetti p 4 N 2 = 0 ∧
    bsoModPBetti p 4 N 3 = 0 ∧ bsoModPBetti p 4 N 4 = 2 ∧ bsoModPBetti p 4 N 5 = 0 := by
  have : CompactSpace (orientedStructure 4 N).B := instCompactSpaceOrientedGrassmannian 4 N
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := bsoModPBetti_three p hp2 (N := N) (by omega)
  have hs : ∀ d ≤ 5, Module.finrank (ZMod p) (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin 4)) (orientedStructure 4 N).tautBundle) d) =
      bsoModPBetti p 3 N d := fun d hd => orientedGysin_sphere_finrank_modP p (k := 4) (N := N) (by omega) (by omega) (by omega)
  have hfinG : ∀ d, FiniteDimensional (ZMod p) (ModPTopCohomology p (orientedStructure 4 N).B d) := fun d => finiteDimensional_modP_orientedGr p (k := 4) (N := N) (by omega) d
  have hfinS : ∀ d, FiniteDimensional (ZMod p) (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin 4)) (orientedStructure 4 N).tautBundle) d) := fun d => finiteDimensional_modP_orientedSphere p (k := 4) (N := N) (by omega) d
  have hbij := fun d (hd : d ≤ 2) => (LinearEquiv.ofBijective _ (modPGysinPullback_bijective_of_lt_pred p 4 _ (orientedTautOrientation 4 N) (orientedStructure 4 N).continuous_norm (by omega : d + 1 < 4))).finrank_eq.trans (hs d (by omega))
  have a0 : bsoModPBetti p 4 N 0 = 1 := (hbij 0 (by omega)).trans h0
  have a1 : bsoModPBetti p 4 N 1 = 0 := (hbij 1 (by omega)).trans h1
  have a2 : bsoModPBetti p 4 N 2 = 0 := (hbij 2 (by omega)).trans h2
  have a3 : bsoModPBetti p 4 N 3 = 0 := by
    have := hfinG 3; have := hfinS 3
    have hle := LinearMap.finrank_le_finrank_of_injective (modPGysinPullback_injective_of_lt p 4 _ (orientedTautOrientation 4 N) (orientedStructure 4 N).continuous_norm (by omega : 3 < 4))
    rw [hs 3 (by omega), h3] at hle; exact Nat.eq_zero_of_le_zero hle
  have a4 : bsoModPBetti p 4 N 4 = 2 := by
    have := hfinG 0; have := hfinG 1; have := hfinG 4; have := hfinS 3; have := hfinS 4
    have hS3 : Subsingleton (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin 4)) (orientedStructure 4 N).tautBundle) 3) := Module.finrank_zero_iff.mp (by rw [hs 3 (by omega), h3])
    have hG1 : Subsingleton (ModPTopCohomology p (orientedStructure 4 N).B 1) := Module.finrank_zero_iff.mp a1
    have hcinj : Function.Injective (modPGysinCup p 4 (orientedStructure 4 N).tautBundle (orientedTautOrientation 4 N) 0) := by
      rw [← LinearMap.ker_eq_bot, modPGysin_exact_at_cup p 3 _ (orientedTautOrientation 4 N) (orientedStructure 4 N).continuous_norm 0]
      exact eq_bot_iff.mpr fun _ ⟨s, hs0⟩ => by rw [← hs0, hS3.elim s 0, map_zero]; rfl
    have hpsurj : Function.Surjective (modPGysinPullback p 4 (orientedStructure 4 N).tautBundle 4) := by
      rw [← LinearMap.range_eq_top, ← modPGysin_exact_at_sphere p 3 _ (orientedTautOrientation 4 N) (orientedStructure 4 N).continuous_norm 1]
      exact eq_top_iff.mpr fun _ _ => hG1.elim _ 0
    have hses := finrank_middle_of_exact_ses_modP _ _ hcinj hpsurj (modPGysin_exact_at_base p 3 _ (orientedTautOrientation 4 N) (orientedStructure 4 N).continuous_norm 0)
    rw [hs 4 (by omega), h4] at hses; change bsoModPBetti p 4 N 4 = bsoModPBetti p 4 N 0 + 1 at hses; omega
  have a5 : bsoModPBetti p 4 N 5 = 0 := by
    have := hfinG 1; have := hfinG 5; have := hfinS 5
    exact finrank_zero_of_exact_between_zeros_modP _ _ (modPGysin_exact_at_base p 3 _ (orientedTautOrientation 4 N) (orientedStructure 4 N).continuous_norm 1) a1 (by rw [hs 5 (by omega), h5])
  exact ⟨a0, a1, a2, a3, a4, a5⟩

private lemma bsoModPBetti_five (hp2 : p ≠ 2) {N : ℕ} (hN : 11 ≤ N) :
    bsoModPBetti p 5 N 0 = 1 ∧ bsoModPBetti p 5 N 1 = 0 ∧ bsoModPBetti p 5 N 2 = 0 ∧
    bsoModPBetti p 5 N 3 = 0 ∧ bsoModPBetti p 5 N 4 = 1 ∧ bsoModPBetti p 5 N 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := bsoModPBetti_four p hp2 (N := N) (by omega)
  have s := fun d hd => bsoModPBetti_odd_step p hp2 (r' := 4) (N := N) (by omega) ⟨2, rfl⟩ (by omega) (d := d) hd
  have a0 : bsoModPBetti p 5 N 0 = 1 := ((s 0 (by omega)).1 (by omega)).trans h0
  have a1 : bsoModPBetti p 5 N 1 = 0 := ((s 1 (by omega)).1 (by omega)).trans h1
  have a2 : bsoModPBetti p 5 N 2 = 0 := ((s 2 (by omega)).1 (by omega)).trans h2
  have a3 : bsoModPBetti p 5 N 3 = 0 := ((s 3 (by omega)).1 (by omega)).trans h3
  have a4 : bsoModPBetti p 5 N 4 = 1 := by have h := (s 4 (by omega)).2 (by omega); norm_num at h; omega
  have a5 : bsoModPBetti p 5 N 5 = 0 := by have h := (s 5 (by omega)).2 (by omega); norm_num at h; omega
  exact ⟨a0, a1, a2, a3, a4, a5⟩

/-- **Stable odd-primary Betti numbers of `Gr̃_k(ℝ^N)` (`k ≥ 5`, `N ≥ k + 6`):** `(1, 0, 0, 0, 1, 0)`. -/
theorem orientedGr_modP_finrank_ge_five (hp2 : p ≠ 2) {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    bsoModPBetti p k N 0 = 1 ∧ bsoModPBetti p k N 1 = 0 ∧ bsoModPBetti p k N 2 = 0 ∧
    bsoModPBetti p k N 3 = 0 ∧ bsoModPBetti p k N 4 = 1 ∧ bsoModPBetti p k N 5 = 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 4
    · subst hm; exact bsoModPBetti_five p hp2 hN
    · have : CompactSpace (orientedStructure (m + 1) N).B := instCompactSpaceOrientedGrassmannian (m + 1) N
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih (by omega) (by omega)
      have hs : ∀ d ≤ 5, Module.finrank (ZMod p) (ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin (m + 1))) (orientedStructure (m + 1) N).tautBundle) d) =
          bsoModPBetti p m N d := fun d hd => orientedGysin_sphere_finrank_modP p (k := m + 1) (N := N) (by omega) (by omega) (by omega)
      have hbij := fun d (hd : d ≤ 4) => (LinearEquiv.ofBijective _ (modPGysinPullback_bijective_of_lt_pred p (m + 1) _ (orientedTautOrientation (m + 1) N) (orientedStructure (m + 1) N).continuous_norm (by omega : d + 1 < m + 1))).finrank_eq.trans (hs d (by omega))
      have h5' : bsoModPBetti p (m + 1) N 5 = 0 := by
        have := finiteDimensional_modP_orientedGr p (k := m + 1) (N := N) (by omega) 5
        have := finiteDimensional_modP_orientedSphere p (k := m + 1) (N := N) (by omega) 5
        have hle := LinearMap.finrank_le_finrank_of_injective (modPGysinPullback_injective_of_lt p (m + 1) _ (orientedTautOrientation (m + 1) N) (orientedStructure (m + 1) N).continuous_norm (by omega : 5 < m + 1))
        rw [hs 5 (by omega), h5] at hle; exact Nat.eq_zero_of_le_zero hle
      exact ⟨(hbij 0 (by omega)).trans h0, (hbij 1 (by omega)).trans h1, (hbij 2 (by omega)).trans h2,
        (hbij 3 (by omega)).trans h3, (hbij 4 (by omega)).trans h4, h5'⟩

/-- `H^0(Gr̃_k(ℝ^N); 𝔽_p) ≃ₗ[ZMod p] ZMod p` (`k ≥ 5`, `N ≥ k + 6`, odd `p`), generated by `1`. -/
def orientedGr_modP_zero_equiv (hp2 : p ≠ 2) {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    ZMod p ≃ₗ[ZMod p] ModPTopCohomology p (OrientedGrassmannian k N) 0 := by
  have : FiniteDimensional (ZMod p) (ModPTopCohomology p (OrientedGrassmannian k N) 0) :=
    finiteDimensional_modP_orientedGr p (k := k) (N := N) (by omega) 0
  have hdim : Module.finrank (ZMod p) (ModPTopCohomology p (OrientedGrassmannian k N) 0) = 1 :=
    (orientedGr_modP_finrank_ge_five p hp2 hk hN).1
  have hone : modPCohomologyOne p (topSSet (OrientedGrassmannian k N)) ≠ 0 := fun h0 => by
    have hc : modPCochainOne p (topSSet (OrientedGrassmannian k N)) = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0)
    let F : Stiefel k N := ⟨fun i j => if i.1 = j.1 then 1 else 0, by
      ext a b; change (∑ i : Fin N, (if i.1 = a.1 then (1 : ℝ) else 0) * (if i.1 = b.1 then 1 else 0)) = if a = b then 1 else 0
      rw [Finset.sum_eq_single ⟨a.1, by omega⟩]; · simp [Fin.ext_iff]
      · intro i _ hi; have : i.1 ≠ a.1 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
    let σ₀ : (topSSet (OrientedGrassmannian k N)) _⦋0⦌ := ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => Quotient.mk _ F, continuous_const⟩
    exact one_ne_zero (congrFun hc σ₀)
  let f : ZMod p →ₗ[ZMod p] ModPTopCohomology p (OrientedGrassmannian k N) 0 := LinearMap.toSpanSingleton (ZMod p) _ (modPCohomologyOne p _)
  have hinj : Function.Injective f := fun a b h => by
    have : (a - b) • modPCohomologyOne p (topSSet (OrientedGrassmannian k N)) = 0 := by rw [sub_smul, sub_eq_zero]; exact h
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hone)
  exact LinearEquiv.ofBijective f ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_self, hdim])).mp hinj⟩

/-- `H^d(Gr̃_k(ℝ^N); 𝔽_p) = 0` for `d ∈ {1, 2, 3, 5}` (`k ≥ 5`, `N ≥ k + 6`, odd `p`). -/
theorem orientedGr_modP_vanish (hp2 : p ≠ 2) {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N)
    {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5) :
    Subsingleton (ModPTopCohomology p (OrientedGrassmannian k N) d) := by
  have : FiniteDimensional (ZMod p) (ModPTopCohomology p (OrientedGrassmannian k N) d) :=
    finiteDimensional_modP_orientedGr p (k := k) (N := N) (by omega) d
  have hdim : Module.finrank (ZMod p) (ModPTopCohomology p (OrientedGrassmannian k N) d) = 0 := by
    obtain ⟨_, h1, h2, h3, _, h5⟩ := orientedGr_modP_finrank_ge_five p hp2 hk hN
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  exact Module.finrank_zero_iff.mp hdim

end ModPBSOInduction

/-! ### 3. Canonical Quaternionic Orientation and Mod-`p` Cohomology of `ℍℙ^n` -/

section QuatProjModP

private def quatLeftMulMat (q : ℍ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![q.re, -q.imI, -q.imJ, -q.imK],
    ![q.imI, q.re, -q.imK, q.imJ],
    ![q.imJ, q.imK, q.re, -q.imI],
    ![q.imK, -q.imJ, q.imI, q.re]]

private lemma quatLeftMulMat_mulVec (q x : ℍ) :
    quatLeftMulMat q *ᵥ eucEquivFin 4 (Quaternion.linearIsometryEquivTuple x) =
      eucEquivFin 4 (Quaternion.linearIsometryEquivTuple (q * x)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i
  · change q.re * x.re + (-q.imI) * x.imI + (-q.imJ) * x.imJ + (-q.imK) * x.imK = (q * x).re; simp; ring
  · change q.imI * x.re + q.re * x.imI + (-q.imK) * x.imJ + q.imJ * x.imK = (q * x).imI; simp; ring
  · change q.imJ * x.re + q.imK * x.imI + q.re * x.imJ + (-q.imI) * x.imK = (q * x).imJ; simp; ring
  · change q.imK * x.re + (-q.imJ) * x.imI + q.imI * x.imJ + q.re * x.imK = (q * x).imK; simp; ring

private lemma quatLeftMulMat_det_pos {q : ℍ} (hq : q ≠ 0) : 0 < (quatLeftMulMat q).det := by
  have hdet : (quatLeftMulMat q).det = (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = 3 from rfl,
      show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl, show (0 : Fin 4).succAbove 2 = 3 from rfl,
      show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
      show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
      show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
    simp [quatLeftMulMat]; ring
  rw [hdet]
  have hpos : 0 < q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 :=
      ⟨by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK],
       by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK],
       by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK],
       by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]⟩
    exact hq (QuaternionAlgebra.ext h0.1 h0.2.1 h0.2.2.1 h0.2.2.2)
  exact sq_pos_of_pos hpos

/-- Canonical orientation on the rank-4 tautological quaternionic line bundle `TautQuatLineFiber n`. -/
def tautQuatLineOrientation (n : ℕ) : OrientedVectorBundle 4 (TautQuatLineFiber n) := by
  let coordMap (i : Fin (n + 1)) (b : QuatProjManifold n) : C(TautQuatLineFiber n b, Fin 4 → ℝ) :=
    ⟨fun v => eucEquivFin 4 (Quaternion.linearIsometryEquivTuple (v.1 i)),
     (eucEquivFin 4).continuous.comp (Quaternion.linearIsometryEquivTuple.continuous.comp
       ((quatProjCLM i).continuous.comp continuous_subtype_val))⟩
  have hcoord_nz : ∀ (i : Fin (n + 1)) (b : QuatProjManifold n), b ∈ hpChartSource n i →
      Set.MapsTo (coordMap i b) {v | v ≠ 0} (finNonzero 4) := fun i b hb v hv => by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
    have hzi : z.1 i ≠ 0 := hb
    obtain ⟨c, hc⟩ := (mem_tautQuatSubmodule_iff n z v.1).mp v.2
    have hc0 : c ≠ 0 := fun h0 => hv (Subtype.ext (by rw [hc, h0]; exact PiLp.ext fun _ => mul_zero _))
    change eucEquivFin 4 (Quaternion.linearIsometryEquivTuple (v.1 i)) ≠ 0
    rw [← eucEquivFin_nonzero 4]; intro h0
    have hvi : v.1 i = 0 := Quaternion.linearIsometryEquivTuple.injective (h0.trans (map_zero _).symm)
    have hzc : z.1 i * c = 0 := by rw [← hvi, hc]; rfl
    exact (mul_eq_zero.mp hzc).elim hzi hc0
  have hcoord_eq : ∀ (i₁ i₂ : Fin (n + 1)) (b : QuatProjManifold n) (h1 : b ∈ hpChartSource n i₁) (h2 : b ∈ hpChartSource n i₂),
      intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero 4) (coordMap i₁ b) (hcoord_nz i₁ b h1) 4 (intStdThomClass 4) =
      intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero 4) (coordMap i₂ b) (hcoord_nz i₂ b h2) 4 (intStdThomClass 4) := by
    intro i₁ i₂ b h1 h2
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
    have hz1 : z.1 i₁ ≠ 0 := h1; have hz2 : z.1 i₂ ≠ 0 := h2
    let q : ℍ := z.1 i₁ * (z.1 i₂)⁻¹
    have hq : q ≠ 0 := mul_ne_zero hz1 (inv_ne_zero hz2)
    have hMdet : 0 < (quatLeftMulMat q).det := quatLeftMulMat_det_pos hq
    have hrel : ∀ v : TautQuatLineFiber n (hpProj n z), coordMap i₁ (hpProj n z) v = quatLeftMulMat q *ᵥ coordMap i₂ (hpProj n z) v := fun v => by
      obtain ⟨c, hc⟩ := (mem_tautQuatSubmodule_iff n z v.1).mp v.2
      change eucEquivFin 4 (Quaternion.linearIsometryEquivTuple (v.1 i₁)) =
        quatLeftMulMat q *ᵥ eucEquivFin 4 (Quaternion.linearIsometryEquivTuple (v.1 i₂))
      rw [show v.1 i₁ = q * v.1 i₂ by change _ = (z.1 i₁ * (z.1 i₂)⁻¹) * _; rw [hc]; change z.1 i₁ * c = (z.1 i₁ * (z.1 i₂)⁻¹) * (z.1 i₂ * c); rw [mul_assoc, ← mul_assoc (z.1 i₂)⁻¹, inv_mul_cancel₀ hz2, one_mul]]
      exact (quatLeftMulMat_mulVec q (v.1 i₂)).symm
    have hc1 := intTopRelCohomologyMap_comp_eq_rg (A := {v | v ≠ 0}) (B := finNonzero 4) (C := finNonzero 4)
      (f := coordMap i₂ (hpProj n z)) (g := matMulVecCont (quatLeftMulMat q)) (h := coordMap i₁ (hpProj n z))
      (hf := hcoord_nz i₂ _ h2) (hg := matMulVec_mapsTo_finNonzero hMdet.ne') (hh := hcoord_nz i₁ _ h1)
      (fun v => (hrel v).symm) 4 (intStdThomClass 4)
    rw [gl_action_intStdThomClass (quatLeftMulMat q) hMdet.ne'] at hc1
    simp only [intMatSign, hMdet, ↓reduceIte, one_zsmul] at hc1
    exact hc1.symm
  refine
    { ori := fun b =>
        let i := Classical.choose (hpAffineChart_exists_mem n b)
        intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero 4) (coordMap i b)
          (hcoord_nz i b (Classical.choose_spec (hpAffineChart_exists_mem n b))) 4 (intStdThomClass 4)
      local_compat := fun b₀ => by
        let i := Classical.choose (hpAffineChart_exists_mem n b₀)
        refine ⟨hpTautTriv n i, inferInstance, 1, Classical.choose_spec (hpAffineChart_exists_mem n b₀), Or.inl rfl, fun b hb => ?_⟩
        rw [one_zsmul]; exact hcoord_eq (Classical.choose (hpAffineChart_exists_mem n b)) i b
          (Classical.choose_spec (hpAffineChart_exists_mem n b)) hb }

/-- `H^0(ℍℙ^n; 𝔽_p) ≃ₗ[ZMod p] ZMod p` for every prime `p` and `n : ℕ`, sending `1 ↦ 1`. -/
def quatProj_modP_zero_equiv (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    ModPTopCohomology p (QuatProjManifold n) 0 ≃ₗ[ZMod p] ZMod p :=
  modPTopCohomology_zero_equiv_of_joined p (hpBasepoint n) fun q => by
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective q
    let e := quatSphereHomeomorphSmoothSphere n
    obtain ⟨γs⟩ := smoothSphere_joined (d := 4 * n + 3) (by omega) (e (quatSphereBasepoint n)) (e w)
    exact ⟨⟨⟨fun t => hpProj n (e.symm (γs t)), (continuous_hpProj n).comp (e.symm.continuous.comp γs.continuous)⟩,
      by change hpProj n (e.symm (γs 0)) = hpBasepoint n; rw [γs.source, e.symm_apply_apply]; rfl,
      by change hpProj n (e.symm (γs 1)) = hpProj n w; rw [γs.target, e.symm_apply_apply]⟩⟩

/-- For every prime `p`, `n : ℕ`, and `m` with `m % 4 ≠ 0` or `m > 4 * n`, `H^m(ℍℙ^n; 𝔽_p) = 0`. -/
theorem quatProj_modP_vanish (p : ℕ) [Fact (Nat.Prime p)] (n m : ℕ) (h : m % 4 ≠ 0 ∨ 4 * n < m) :
    Subsingleton (ModPTopCohomology p (QuatProjManifold n) m) := by
  induction n generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rcases h with hmod | hgt <;> omega : m ≠ 0)
    have := modPCohomology_subsingleton_of_int p (topSSet PUnit.{1}) (k + 1)
      (intPUnitCohomology_pos_subsingleton (k + 1) (by omega))
      (fun y _ => (intPUnitCohomology_pos_subsingleton (k + 2) (by omega)).elim y 0)
    exact (modPTopCohEquivOfHomeo p hpZeroHomeomorphPUnit (k + 1)).toEquiv.subsingleton_congr.mp inferInstance
  | succ n ih =>
    by_cases hm4 : m < 4
    · have hm0 : 1 ≤ m := by rcases h with hmod | hgt <;> omega
      have := modPThomSpace_lt_subsingleton p (TautQuatLineFiber n) (tautQuatLineOrientation n)
        (continuous_tautQuatLineFiber_norm n) hm0 hm4
      exact (modPTopCohEquivOfHomeo p (thomTautQuatLineHomeomorphQuatProj n) m).symm.toEquiv.subsingleton_congr.mp inferInstance
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      have := ih k (by rcases h with hmod | hgt; exact Or.inl (by omega); exact Or.inr (by omega))
      exact ((modPThomSpaceIso p (TautQuatLineFiber n) (tautQuatLineOrientation n)
        (continuous_tautQuatLineFiber_norm n) (k := k) (by omega)).trans
        (modPTopCohEquivOfHomeo p (thomTautQuatLineHomeomorphQuatProj n) (k + 4)).symm).toEquiv.subsingleton_congr.mp inferInstance

/-- Concrete non-vacuous sanity check at `p = 3`: `H^0(Gr̃_5(ℝ^11); 𝔽_3) ≃ 𝔽_3`,
`H^5(Gr̃_5(ℝ^11); 𝔽_3) = 0`, `H^0(ℍℙ^2; 𝔽_3) ≃ 𝔽_3`, and `H^5(ℍℙ^2; 𝔽_3) = 0`. -/
theorem modPGysinBSO_sanity :
    Nonempty (ZMod 3 ≃ₗ[ZMod 3] ModPTopCohomology 3 (OrientedGrassmannian 5 11) 0) ∧
    Subsingleton (ModPTopCohomology 3 (OrientedGrassmannian 5 11) 5) ∧
    Nonempty (ModPTopCohomology 3 (QuatProjManifold 2) 0 ≃ₗ[ZMod 3] ZMod 3) ∧
    Subsingleton (ModPTopCohomology 3 (QuatProjManifold 2) 5) :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ⟨⟨orientedGr_modP_zero_equiv 3 (by decide) le_rfl (by omega)⟩,
   orientedGr_modP_vanish 3 (by decide) le_rfl (by omega) (Or.inr (Or.inr (Or.inr rfl))),
   ⟨quatProj_modP_zero_equiv 3 2⟩,
   quatProj_modP_vanish 3 2 5 (Or.inl (by decide))⟩

end QuatProjModP

end SymmetryPhysics.Topology.GeometricBordism.ModPTopology
