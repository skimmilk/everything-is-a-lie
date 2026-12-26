/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.ProductEMCohomology
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomIsomorphism
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingPiEquiv

/-!
# Connectivity, 2-Torsion of `MO(k, N)`, and Cohomology Equivalence of `moSplittingMap`

Establishes the homotopy and mod-2 cohomology properties of the tautological Thom space `MO(k, N)`
and the simplicial splitting map `moSplittingMap k N M : topSSet (MO k N) ⟶ moSplittingTarget k M`:

1. **Connectivity (`pathConnectedSpace_MO`, `mo_kanPi_subsingleton_of_lt`):** `MO(k, N)` is
   `(k - 1)`-connected: `Subsingleton (kanPi (topSSet (MO k N)) (topSSetPoint (moBasePoint k N)) m)`
   for every `m < k` via zero-section transversality (`exists_transverse_approx_mo`) and radial
   retraction away from the zero section (`homotopyClass_eq_zero_of_isEmpty_zeroPreimage`).
2. **2-Torsion (`mo_kanPi_two_torsion`):** for every `m` with `m + 2 < 2 * k` and `m + 3 ≤ N`,
   every `x : kanPi (topSSet (MO k N)) (topSSetPoint (moBasePoint k N)) (m + 1)` satisfies
   `x * x = 1`, via `singPiAddEquiv` and `pontryaginThomEquiv`.
3. **Cohomology isomorphism (`moSplittingMap_cohomologyMap_bijective`):** for `M < k` and
   `M < N - k`, `moSplittingMap k N M` induces a bijection on `H^d(-; 𝔽₂)` for every `d ≤ k + M`,
   combining `moSplittingTarget_sumMap_bijective`, `serre_KZ2_stable_equiv`, and
   `moFreeAModuleHom_bijective`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology Matrix
open scoped BigOperators Classical unitInterval

namespace SymmetryPhysics.Topology.GeometricBordism

open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
open SymmetryPhysics.Topology.GeometricBordism.SerreKZ2
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.SingKan
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS

/-! ### 1. Connectivity and 2-Torsion of `MO(k, N)` -/

section ConnectivityAndTwoTorsion

lemma topSSetPoint_eq_toSSetObj₀Equiv_symm {X : Type} [TopologicalSpace X] (x₀ : X) :
    topSSetPoint x₀ = TopCat.toSSetObj₀Equiv.symm x₀ := by
  apply (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).injective
  rw [Equiv.apply_symm_apply]; rfl

private lemma exists_unit_tautFiber {k N : ℕ} (hk : 1 ≤ k) (P : Grassmannian k N) :
    ∃ u : TautFiber k N P, ‖u‖ = 1 := by
  have hPne : P.1 ≠ 0 := fun h0 => by
    have htr := P.2.2.2; rw [h0, Matrix.trace_zero] at htr
    exact absurd htr.symm (Nat.cast_ne_zero.mpr (by omega))
  have hex : ∃ i j : Fin N, P.1 i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hPne (Matrix.ext fun i j => hall i j)
  rcases hex with ⟨i, j, hij⟩
  let w : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j (1 : ℝ)
  let v : TautFiber k N P := grProjFiber P w
  have hvne : v ≠ 0 := fun hv0 => by
    have h1 := congrArg (fun z : TautFiber k N P => (z.1 : Fin N → ℝ) i) hv0
    change (P.1 *ᵥ (EuclideanSpace.single j (1 : ℝ) : Fin N → ℝ)) i = 0 at h1
    have h2 : (P.1 *ᵥ (EuclideanSpace.single j (1 : ℝ) : Fin N → ℝ)) i = P.1 i j := by
      simp [Matrix.mulVec, dotProduct]
    exact hij (h2.symm.trans h1)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']

/-- `MO(k, N)` is path-connected for every `k ≥ 1`. -/
theorem pathConnectedSpace_MO {k N : ℕ} (hk : 1 ≤ k) : PathConnectedSpace (MO k N) := by
  refine pathConnectedSpace_iff_eq.mpr ⟨moBasePoint k N, Set.eq_univ_of_forall fun x => ?_⟩
  change Joined (moBasePoint k N) x; symm
  induction x using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => exact Joined.refl _
    | inl p =>
      rcases p with ⟨⟨P, v⟩, hv⟩
      obtain ⟨u, hu⟩ := exists_unit_tautFiber hk P
      have hpath : ∀ (w : TautFiber k N P) (hw : ‖w‖ ≤ 1),
          Joined (thomMk (F := EuclideanSpace ℝ (Fin k)) (E := TautFiber k N)
              ⟨Bundle.TotalSpace.mk P (0 : TautFiber k N P), by simp⟩)
            (thomMk (F := EuclideanSpace ℝ (Fin k)) (E := TautFiber k N) ⟨Bundle.TotalSpace.mk P w, hw⟩) :=
        fun w hw => ⟨{
          toFun := fun t => thomMk ⟨Bundle.TotalSpace.mk P ((t : ℝ) • w), by
            change ‖(t : ℝ) • w‖ ≤ 1
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
            exact mul_le_one₀ t.2.2 (norm_nonneg _) hw⟩
          continuous_toFun := by
            refine continuous_thomMk.comp (Continuous.subtype_mk ?_ _)
            rw [(isInducing_tautEmbed k N).continuous_iff]
            exact continuous_const.prodMk (continuous_subtype_val.smul continuous_const)
          source' := congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (zero_smul ℝ w))))
          target' := congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (one_smul ℝ w)))) }⟩
      have hbase : thomMk (F := EuclideanSpace ℝ (Fin k)) (E := TautFiber k N)
          ⟨Bundle.TotalSpace.mk P u, hu.le⟩ = moBasePoint k N :=
        thomMk_eq_basepoint_of_norm_eq_one _ hu
      rw [← hbase]
      exact (hpath v hv).symm.trans (hpath u hu.le)

/-- For any path-connected topological space `X`, `π_0(Sing X)` is a `Subsingleton`. -/
theorem kanPi_zero_subsingleton_of_pathConnected {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) :
    Subsingleton (kanPi (topSSet X) (topSSetPoint x₀) 0) := by
  have _ : SSet.KanComplex (topSSet X) := topCat_toSSet_kanComplex (TopCat.of X)
  have _ : Subsingleton (SSet.π₀ (topSSet X)) := ⟨fun a b => by
    suffices h : ∀ c : SSet.π₀ (topSSet X), c = SSet.π₀.mk (topSSetPoint x₀) from
      (h a).trans (h b).symm
    intro c; induction c with | mk s =>
    let y : X := ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌) s) (stdSimplex.vertex 0)
    obtain ⟨γ⟩ := PathConnectedSpace.joined y x₀
    let e : (topSSet X) _⦋1⦌ := ((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm
      ⟨fun t => γ ⟨t.1 1, t.2.1 1, by
          have hs := t.2.2; rw [Fin.sum_univ_two] at hs; linarith [t.2.1 0]⟩,
        γ.continuous.comp (Continuous.subtype_mk ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val) _)⟩
    refine SSet.π₀.sound (SSet.Edge.mk e ?_ ?_)
    · apply ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
      have ht : t = stdSimplex.vertex 0 := Subtype.ext <| funext fun i => by
        rw [Fin.eq_zero i]; simpa [stdSimplex.vertex] using t.2.2
      rw [ht, TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
      change γ ⟨(stdSimplex.map (1 : Fin 2).succAbove (stdSimplex.vertex 0)).1 1, _⟩ = y
      exact (congrArg γ (Subtype.ext (stdSimplex_map_succAbove_self (1 : Fin 2) _))).trans γ.source
    · apply ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
      have ht : t = stdSimplex.vertex 0 := Subtype.ext <| funext fun i => by
        rw [Fin.eq_zero i]; simpa [stdSimplex.vertex] using t.2.2
      rw [ht, TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
      change γ ⟨(stdSimplex.map (0 : Fin 2).succAbove (stdSimplex.vertex 0)).1 1, _⟩ = x₀
      have h1 : (stdSimplex.map (0 : Fin 2).succAbove (stdSimplex.vertex 0)).1 1 = ((1 : unitInterval) : ℝ) := by
        simp [stdSimplex.map, stdSimplex.vertex]
      exact (congrArg γ (Subtype.ext h1)).trans γ.target⟩
  exact (kanPiZeroEquiv (topSSet X) (topSSetPoint x₀)).subsingleton

/-- For `0 < m < k`, the topological homotopy group `π_m(MO(k, N))` vanishes. -/
theorem mo_pointedHomotopyGroup_subsingleton_of_lt {m k N : ℕ} (hm0 : 0 < m) (hmk : m < k) :
    Subsingleton (PointedHomotopyGroup m (MO k N) (moBasePoint k N)) := by
  have _ : Nonempty (Fin m) := fin_nonempty_of_one_le hm0
  refine ⟨fun α β => ?_⟩
  suffices hzero : ∀ γ : PointedHomotopyGroup m (MO k N) (moBasePoint k N), γ = 0 from
    (hzero α).trans (hzero β).symm
  intro γ
  obtain ⟨f, hf_eq⟩ := exists_ballSupportedMO_of_homotopyClass m k N γ
  obtain ⟨h, hh_eq, ⟨T_h⟩⟩ := exists_transverse_approx_mo f
  have hEmpty : IsEmpty (ZeroPreimage h) := ⟨fun x => by
    have hxD : x.1 ∈ T_h.nbhd := T_h.zero_subset ⟨Set.mem_univ _, x.2⟩
    obtain ⟨e, he⟩ := grChart_exists_mem (T_h.baseProj x.1 hxD)
    have hv0 : T_h.fiberVec x.1 = 0 := (T_h.mem_zeroSection_iff hxD).mp x.2
    have hsurj := (T_h.transverse x.1 (Set.mem_univ _) x.2).2 hv0 e he
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hle
    omega⟩
  rw [← hf_eq, ← hh_eq]
  exact homotopyClass_eq_zero_of_isEmpty_zeroPreimage h hEmpty

/-- **`MO(k, N)` is `(k - 1)`-connected:** for every `m < k`,
`kanPi (topSSet (MO k N)) (topSSetPoint (moBasePoint k N)) m` is a `Subsingleton`. -/
theorem mo_kanPi_subsingleton_of_lt {m k N : ℕ} (hmk : m < k) :
    Subsingleton (kanPi (topSSet (MO k N)) (topSSetPoint (moBasePoint k N)) m) := by
  cases m with
  | zero =>
    have _ : PathConnectedSpace (MO k N) := pathConnectedSpace_MO (by omega)
    exact kanPi_zero_subsingleton_of_pathConnected (moBasePoint k N)
  | succ m' =>
    have _ : Subsingleton (PointedHomotopyGroup (m' + 1) (MO k N) (moBasePoint k N)) :=
      mo_pointedHomotopyGroup_subsingleton_of_lt (Nat.succ_pos m') hmk
    rw [topSSetPoint_eq_toSSetObj₀Equiv_symm]
    have _ : Subsingleton (Additive (kanPi (topSSet (MO k N))
        (TopCat.toSSetObj₀Equiv.symm (moBasePoint k N)) (m' + 1))) :=
      (singPiAddEquiv m' (MO k N) (moBasePoint k N)).toEquiv.subsingleton
    exact Additive.ofMul.subsingleton

/-- **2-Torsion on `π_{m+1}(MO(k, N))`:** for every `m` with `m + 2 < 2 * k` and `m + 3 ≤ N`,
every `x : kanPi (topSSet (MO k N)) (topSSetPoint (moBasePoint k N)) (m + 1)` satisfies `x * x = 1`. -/
theorem mo_kanPi_two_torsion {m k N : ℕ} (hmk2 : m + 2 < 2 * k) (hN : m + 3 ≤ N)
    (x : kanPi (topSSet (MO k N)) (topSSetPoint (moBasePoint k N)) (m + 1)) :
    letI : SSet.KanComplex (topSSet (MO k N)) := topCat_toSSet_kanComplex (TopCat.of (MO k N))
    x * x = 1 := by
  let _ : SSet.KanComplex (topSSet (MO k N)) := topCat_toSSet_kanComplex (TopCat.of (MO k N))
  by_cases hlt : m + 1 < k
  · have _ := mo_kanPi_subsingleton_of_lt (N := N) hlt
    exact Subsingleton.elim _ _
  · let n : ℕ := m + 1 - k
    have hnk : n + k = m + 1 := by omega
    have hnk_lt : n + 1 < k := by omega
    have hnk_N : n + k + 2 ≤ N := by omega
    have _ : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
    have hpt_add : ∀ y : PointedHomotopyGroup (n + k) (MO k N) (moBase k N), y + y = 0 := fun y => by
      obtain ⟨b, rfl⟩ := (pontryaginThomEquiv.{0} n k N hnk_lt hnk_N).surjective y
      change pontryaginThomHom.{0} n k N hnk_lt hnk_N b + pontryaginThomHom.{0} n k N hnk_lt hnk_N b = 0
      rw [← map_add, UnorientedBordismGroupK.add_self_eq_zero, map_zero]
    have hpt_add' : ∀ y : PointedHomotopyGroup (m + 1) (MO k N) (moBasePoint k N), y + y = 0 :=
      (show ∀ {a b : ℕ} [Nonempty (Fin a)] [Nonempty (Fin b)] (hab : a = b),
          (∀ y : PointedHomotopyGroup a (MO k N) (moBase k N), y + y = 0) →
          ∀ y : PointedHomotopyGroup b (MO k N) (moBasePoint k N), y + y = 0 by
        rintro _ _ _ _ rfl h; exact h) hnk hpt_add
    have hEq := topSSetPoint_eq_toSSetObj₀Equiv_symm (moBasePoint k N)
    suffices ∀ (b₀ : (topSSet (MO k N)) _⦋0⦌) (hb : b₀ = TopCat.toSSetObj₀Equiv.symm (moBasePoint k N))
        (z : kanPi (topSSet (MO k N)) b₀ (m + 1)), z * z = 1 from this _ hEq x
    rintro _ rfl z
    have h0 := hpt_add' (singPiAddEquiv m (MO k N) (moBasePoint k N) (Additive.ofMul z))
    rw [← map_add] at h0
    have h1 := (singPiAddEquiv m (MO k N) (moBasePoint k N)).injective (h0.trans (map_zero _).symm)
    exact congrArg Additive.toMul h1

end ConnectivityAndTwoTorsion

/-! ### 2. `moSplittingMap` Induces a Mod-2 Cohomology Isomorphism in Degrees `d ≤ k + M` -/

section SplittingCohomologyIso

lemma emFundAbsClass_eq_emFundClass (m : ℕ) : emFundAbsClass m = emFundClass m := rfl

private lemma cohMap_comp' {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (d : ℕ)
    (u : Mod2CapProduct.Cohomology S₃ d) :
    Mod2CapProduct.cohomologyMap (f ≫ g) d u =
      Mod2CapProduct.cohomologyMap f d (Mod2CapProduct.cohomologyMap g d u) :=
  Quotient.inductionOn' u fun _ => rfl

private def relCastEquiv {X : Type} [TopologicalSpace X] {A : Set X} {p q : ℕ} (h : p = q) :
    topRelCohomology X A p ≃ₗ[ZMod 2] topRelCohomology X A q := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

private def absCastEquiv {X : Type} [TopologicalSpace X] {p q : ℕ} (h : p = q) :
    topCohomology X p ≃ₗ[ZMod 2] topCohomology X q := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

private lemma relCastEquiv_eq {X : Type} [TopologicalSpace X] {A : Set X} {p q : ℕ} (h : p = q)
    (z : topRelCohomology X A p) :
    relCastEquiv h z = relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h z := by subst h; rfl

private lemma absCastEquiv_eq {X : Type} [TopologicalSpace X] {p q : ℕ} (h : p = q)
    (z : topCohomology X p) :
    absCastEquiv h z = Mod2CapProduct.cohomologyCast (topSSet X) h z := by subst h; rfl

private lemma cohomologyMap_ssetSqList {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (L : List ℕ) (m : ℕ)
    (u : Mod2CapProduct.Cohomology S₂ m) :
    Mod2CapProduct.cohomologyMap f (m + L.sum) (ssetSqList S₂ L m u) =
      ssetSqList S₁ L m (Mod2CapProduct.cohomologyMap f m u) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hmc : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (w : Mod2CapProduct.Cohomology S₂ a₁),
        Mod2CapProduct.cohomologyMap f a₂ (TransgressionSS.cohomologyCast S₂ ha w) =
          TransgressionSS.cohomologyCast S₁ ha (Mod2CapProduct.cohomologyMap f a₁ w) := by rintro _ _ rfl _; rfl
    change Mod2CapProduct.cohomologyMap f _ (TransgressionSS.cohomologyCast S₂ _ (ssetSq S₂ _ a (ssetSqList S₂ L m u))) = _
    rw [hmc, cohomologyMap_ssetSq, ih]; rfl

private lemma relToAbs_relSq_gen {X : Type} [TopologicalSpace X] {A : Set X} (q i : ℕ)
    (z : topRelCohomology X A q) :
    relToAbs (topSSet X) (subspaceSubcomplex X A) (q + i)
        (relSq (topSSet X) (subspaceSubcomplex X A) q i z) =
      ssetSq (topSSet X) q i (relToAbs (topSSet X) (subspaceSubcomplex X A) q z) := by
  by_cases hiq : i ≤ q
  · refine Quotient.inductionOn' z fun α => ?_
    change relToAbs _ _ (q + i) (relSq _ _ q i (relCohomologyMk _ _ q α)) =
      ssetSq _ q i (Mod2CapProduct.cohomologyMk _ q ⟨α.1, α.2.2⟩)
    rw [relSq_mk_of_le _ _ hiq α, ssetSq_mk_of_le _ hiq]; rfl
  · rw [relSq_of_gt _ _ (lt_of_not_ge hiq), ssetSq_of_gt _ (lt_of_not_ge hiq), map_zero]

private lemma relToAbs_cast_gen {X : Type} [TopologicalSpace X] {A : Set X} {p q : ℕ} (h : p = q)
    (z : topRelCohomology X A p) :
    relToAbs (topSSet X) (subspaceSubcomplex X A) q
        (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h z) =
      Mod2CapProduct.cohomologyCast (topSSet X) h (relToAbs (topSSet X) (subspaceSubcomplex X A) p z) := by
  subst h; rfl

private lemma relToAbs_topRelSteenrodAct_sqMonomial {X : Type} [TopologicalSpace X] {A : Set X}
    (L : List ℕ) (q : ℕ) (z : topRelCohomology X A q) :
    relToAbs (topSSet X) (subspaceSubcomplex X A) (q + L.sum)
        (topRelSteenrodAct X A L.sum q ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ z) =
      ssetSqList (topSSet X) L q (relToAbs (topSSet X) (subspaceSubcomplex X A) q z) := by
  induction L with
  | nil =>
    have h1 : topRelSteenrodAct X A 0 q ⟨sqMonomial [], sqMonomial_mem_steenrodDeg []⟩ z = z :=
      ((relAModule X A).actA_eq_of_val_eq (b := ⟨1, one_mem_steenrodDeg⟩) sqMonomial_nil z).trans
        ((relAModule X A).actA_one q z)
    exact congrArg (relToAbs (topSSet X) (subspaceSubcomplex X A) q) h1
  | cons a L ih =>
    have hmul := (relAModule X A).actA_mul_cast a L.sum q ⟨sqGen a, sqGen_mem_steenrodDeg a⟩
      ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ z
    have hact : topRelSteenrodAct X A (a + L.sum) q
        ⟨sqGen a * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg a) (sqMonomial_mem_steenrodDeg L)⟩ z =
      relCohomologyCast (topSSet X) (subspaceSubcomplex X A) (by omega : q + L.sum + a = q + (a + L.sum))
        (relSq (topSSet X) (subspaceSubcomplex X A) (q + L.sum) a
          (topRelSteenrodAct X A L.sum q ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ z)) := by
      refine hmul.trans ?_
      change relCohomologyCast (topSSet X) (subspaceSubcomplex X A) _
        (relSteenrodAct (topSSet X) (subspaceSubcomplex X A) a (q + L.sum) ⟨sqGen a, sqGen_mem_steenrodDeg a⟩
          (topRelSteenrodAct X A L.sum q ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ z)) = _
      rw [relSteenrodAct_sqGen]
    change relToAbs (topSSet X) (subspaceSubcomplex X A) (q + (a + L.sum))
      (topRelSteenrodAct X A (a + L.sum) q
        ⟨sqGen a * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg a) (sqMonomial_mem_steenrodDeg L)⟩ z) = _
    rw [hact, relToAbs_cast_gen, relToAbs_relSq_gen, ih]
    have hcast_eq : ∀ {u v : ℕ} (h : u = v) (w : topCohomology X u),
        Mod2CapProduct.cohomologyCast (topSSet X) h w = TransgressionSS.cohomologyCast (topSSet X) h w := by
      rintro _ _ rfl _; rfl
    exact hcast_eq _ _

/-- Below the bundle rank `k`, `H^d(MO(k, N); 𝔽₂) = 0` for `0 < d < k`. -/
theorem mo_cohomology_subsingleton_of_lt {k N d : ℕ} (hd0 : 0 < d) (hdk : d < k) :
    Subsingleton (topCohomology (MO k N) d) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have _ : Subsingleton (topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N))
      (nonzeroSet _ (TautFiber k N)) (d' + 1)) :=
    thom_relCohomology_lt_subsingleton k (TautFiber k N) hdk
  have _ : Subsingleton (topRelCohomology (MO k N) {moBasePoint k N} (d' + 1)) :=
    (thomSpaceRelCohomologyEquiv (TautFiber k N) (continuous_tautFiber_norm k N) (d' + 1)).toEquiv.subsingleton
  exact (relToAbsPointEquiv (MO k N) (moBasePoint k N) d').symm.toEquiv.subsingleton

/-- **Main Cohomology Isomorphism Theorem for `moSplittingMap`:**
for `M < k` and `M < N - k`, the simplicial splitting map
`moSplittingMap k N M : topSSet (MO k N) ⟶ moSplittingTarget k M` induces a bijection on
`H^d(-; 𝔽₂)` for every `d ≤ k + M`. -/
theorem moSplittingMap_cohomologyMap_bijective {k N M : ℕ} (hMk : M < k) (hMN : M < N - k)
    (d : ℕ) (hd : d ≤ k + M) :
    Function.Bijective (Mod2CapProduct.cohomologyMap (moSplittingMap k N M) d) := by
  by_cases hd0 : d = 0
  · subst hd0
    have _ : PathConnectedSpace (MO k N) := pathConnectedSpace_MO (by omega)
    have hMO0 : ∀ u : topCohomology (MO k N) 0,
        u = evalAtBasepoint (topSSetPoint (moBasePoint k N)) u • SimplicialSerre.cohomologyOne (topSSet (MO k N)) :=
      fun u => Quotient.inductionOn' u fun c => by
        change cohomologyMk _ 0 c = c.1 (topSSetPoint (moBasePoint k N)) • cohomologyMk _ 0 _
        rw [← map_smul]; congr 1; apply Subtype.ext; funext τ
        change c.1 τ = c.1 (topSSetPoint (moBasePoint k N)) * 1; rw [mul_one]
        have hτ : τ = topSSetPoint (((TopCat.of (MO k N)).toSSetObjEquiv (op ⦋0⦌) τ) (stdSimplex.vertex 0)) := by
          apply ((TopCat.of (MO k N)).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
          have ht : t = stdSimplex.vertex 0 := Subtype.ext <| funext fun i => by
            rw [Fin.eq_zero i]; simpa [stdSimplex.vertex] using t.2.2
          rw [ht]; rfl
        rw [hτ]; exact cocycle_zero_const_of_pathConnected c.2 _ (moBasePoint k N)
    have hev : ∀ u : Mod2CapProduct.Cohomology (moSplittingTarget k M) 0,
        evalAtBasepoint (topSSetPoint (moBasePoint k N)) (Mod2CapProduct.cohomologyMap (moSplittingMap k N M) 0 u) =
          evalAtBasepoint (moSplittingTargetBase k M) u := fun u =>
      Quotient.inductionOn' u fun c => congrArg c.1 (moSplittingMap_base k N M)
    refine ⟨fun u₁ u₂ h => ?_, fun y => ⟨evalAtBasepoint (topSSetPoint (moBasePoint k N)) y •
        SimplicialSerre.cohomologyOne (moSplittingTarget k M), ?_⟩⟩
    · rw [moSplittingTarget_H0_connected (by omega) u₁, moSplittingTarget_H0_connected (by omega) u₂,
        ← hev u₁, ← hev u₂, h]
    · rw [map_smul, show Mod2CapProduct.cohomologyMap (moSplittingMap k N M) 0
          (SimplicialSerre.cohomologyOne (moSplittingTarget k M)) =
          SimplicialSerre.cohomologyOne (topSSet (MO k N)) from rfl, ← hMO0 y]
  · by_cases hdk : d < k
    · have _ := mo_cohomology_subsingleton_of_lt (N := N) (by omega) hdk
      have _ : ∀ ν : NonDyadicMonoLe M, Subsingleton (Mod2CapProduct.Cohomology
          (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)) d) :=
        fun ν => em_cohomology_subsingleton_of_lt (by omega) (by omega)
      have _ : Subsingleton ((ν : NonDyadicMonoLe M) → Mod2CapProduct.Cohomology
          (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)) d) := inferInstance
      have _ : Subsingleton (Mod2CapProduct.Cohomology (moSplittingTarget k M) d) :=
        (Equiv.ofBijective _ (moSplittingTarget_sumMap_bijective (k := k) (M := M) (by omega) (by omega))).symm.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    · let t : ℕ := d - k
      have htM : t ≤ M := by omega
      have hMO_bij : Function.Bijective ((moFreeAModuleHom k N).toFun t) :=
        moFreeAModuleHom_bijective k N t (by omega) (by omega)
      let eAbs : topRelCohomology (MO k N) {moBasePoint k N} (t + k) ≃ₗ[ZMod 2] topCohomology (MO k N) d :=
        (relCastEquiv (by omega : t + k = (d - 1) + 1)).trans
          ((relToAbsPointEquiv (MO k N) (moBasePoint k N) (d - 1)).trans
            (absCastEquiv (by omega : (d - 1) + 1 = d)))
      let Φ_MO : freeNonDyadicAModule.carrier t →ₗ[ZMod 2] topCohomology (MO k N) d :=
        eAbs.toLinearMap.comp ((moFreeAModuleHom k N).toFun t)
      have hΦ_MO_bij : Function.Bijective Φ_MO := eAbs.bijective.comp hMO_bij
      let Φ_EM_coords : freeNonDyadicAModule.carrier t →ₗ[ZMod 2]
          ((ν : NonDyadicMonoLe M) → Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)) d) :=
        { toFun := fun f ν =>
            if h : nonDyadicMonoDeg ν.1 ≤ t then
              Mod2CapProduct.cohomologyCast (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1))
                (by omega : (k + nonDyadicMonoDeg ν.1) + (t - nonDyadicMonoDeg ν.1) = d)
                (serre_KZ2_stable_equiv (k + nonDyadicMonoDeg ν.1) (t - nonDyadicMonoDeg ν.1) (by omega) (f ⟨ν.1, h⟩))
            else 0
          map_add' := fun f g => funext fun ν => by
            by_cases h : nonDyadicMonoDeg ν.1 ≤ t
            · simp only [Pi.add_apply, dif_pos h]
              change Mod2CapProduct.cohomologyCast _ _ (serre_KZ2_stable_equiv _ _ _ (f ⟨ν.1, h⟩ + g ⟨ν.1, h⟩)) = _
              rw [map_add, map_add]
            · simp [h]
          map_smul' := fun c f => funext fun ν => by
            by_cases h : nonDyadicMonoDeg ν.1 ≤ t
            · simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply]
              change Mod2CapProduct.cohomologyCast _ _ (serre_KZ2_stable_equiv _ _ _ (c • f ⟨ν.1, h⟩)) = _
              rw [map_smul, map_smul]
            · simp [h] }
      have hΦ_EM_coords_bij : Function.Bijective Φ_EM_coords := by
        refine ⟨fun f g hfg => funext fun ω => ?_, fun y => ⟨fun ω => ?_, funext fun ν => ?_⟩⟩
        · have hν := congrFun hfg ⟨ω.1, le_trans ω.2 htM⟩
          simp only [Φ_EM_coords, LinearMap.coe_mk, AddHom.coe_mk, dif_pos ω.2] at hν
          have hcast_inj : ∀ {u v : ℕ} (e : u = v)
              (a b : Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ω.1)) u),
              Mod2CapProduct.cohomologyCast _ e a = Mod2CapProduct.cohomologyCast _ e b → a = b := by
            rintro _ _ rfl _ _ h; exact h
          exact (serre_KZ2_stable_equiv _ _ _).injective (hcast_inj _ _ _ hν)
        · exact (serre_KZ2_stable_equiv (k + nonDyadicMonoDeg ω.1) (t - nonDyadicMonoDeg ω.1) (by omega)).symm
            (Mod2CapProduct.cohomologyCast _ (by omega) (y ⟨ω.1, le_trans ω.2 htM⟩))
        · change (if h : nonDyadicMonoDeg ν.1 ≤ t then _ else 0) = y ν
          by_cases h : nonDyadicMonoDeg ν.1 ≤ t
          · rw [dif_pos h, LinearEquiv.apply_symm_apply]
            have hcc : ∀ {u v : ℕ} (e : u = v)
                (z : Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)) v),
                Mod2CapProduct.cohomologyCast _ e (Mod2CapProduct.cohomologyCast _ e.symm z) = z := by rintro _ _ rfl _; rfl
            exact hcc _ (y ν)
          · rw [dif_neg h]
            have _ := em_cohomology_subsingleton_of_lt (m := k + nonDyadicMonoDeg ν.1) (d := d) (by omega) (by omega)
            exact Subsingleton.elim _ _
      let Φ_EM : freeNonDyadicAModule.carrier t →ₗ[ZMod 2] Mod2CapProduct.Cohomology (moSplittingTarget k M) d :=
        (moSplittingTargetSumMap k M d).comp Φ_EM_coords
      have hΦ_EM_bij : Function.Bijective Φ_EM :=
        (moSplittingTarget_sumMap_bijective (k := k) (M := M) (by omega) (by omega)).comp hΦ_EM_coords_bij
      have hcomm : ∀ f : freeNonDyadicAModule.carrier t,
          Mod2CapProduct.cohomologyMap (moSplittingMap k N M) d (Φ_EM f) = Φ_MO f := fun f => by
        have hLHS_sum : Mod2CapProduct.cohomologyMap (moSplittingMap k N M) d (Φ_EM f) =
            ∑ ω : NonDyadicMonoLe t,
              Mod2CapProduct.cohomologyMap (moSplittingMap k N M ≫ moSplittingProj k M ⟨ω.1, le_trans ω.2 htM⟩) d
                (Mod2CapProduct.cohomologyCast (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ω.1))
                  (by omega : (k + nonDyadicMonoDeg ω.1) + (t - nonDyadicMonoDeg ω.1) = d)
                  (serre_KZ2_stable_equiv (k + nonDyadicMonoDeg ω.1) (t - nonDyadicMonoDeg ω.1) (by omega) (f ω))) := by
          simp only [Φ_EM, moSplittingTargetSumMap, Φ_EM_coords, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
          rw [← Finset.sum_filter_of_ne (p := fun ν : NonDyadicMonoLe M => nonDyadicMonoDeg ν.1 ≤ t) fun ν _ hne => by
            by_contra hnot; exact hne (by rw [dif_neg hnot, map_zero, map_zero])]
          refine Finset.sum_bij (fun ν hν => ⟨ν.1, (Finset.mem_filter.mp hν).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact Subtype.ext (congrArg (Subtype.val : NonDyadicMonoLe t → _) h)
          · intro ω _; exact ⟨⟨ω.1, le_trans ω.2 htM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2⟩, rfl⟩
          · intro ν hν
            have hle : nonDyadicMonoDeg ν.1 ≤ t := (Finset.mem_filter.mp hν).2
            rw [dif_pos hle, ← cohMap_comp']
        have hRHS_sum : Φ_MO f = ∑ ω : NonDyadicMonoLe t,
            Mod2CapProduct.cohomologyCast (topSSet (MO k N)) (by omega : (k + nonDyadicMonoDeg ω.1) + (t - nonDyadicMonoDeg ω.1) = d)
              (relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) _
                (topRelSteenrodAct (MO k N) {moBasePoint k N} (t - nonDyadicMonoDeg ω.1) (k + nonDyadicMonoDeg ω.1)
                  (f ω) (moBasisClass k N ω.1))) := by
          conv_lhs => rw [freeNonDyadic_eq_sum_actA_gen t f]
          rw [map_sum Φ_MO]
          refine Finset.sum_congr rfl fun ω _ => ?_
          change eAbs ((moFreeAModuleHom k N).toFun t _) = _
          rw [AHom.map_castDeg, (moFreeAModuleHom k N).map_actA]
          have hact_cast : ∀ {a b : ℕ} (hab : a = b) (p : ℕ) (u : steenrodDeg p)
              (z : topRelCohomology (MO k N) {moBasePoint k N} a),
              topRelSteenrodAct (MO k N) {moBasePoint k N} p b u
                  (relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) hab z) =
                relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
                  (congrArg (· + p) hab) (topRelSteenrodAct (MO k N) {moBasePoint k N} p a u z) := by
            rintro _ _ rfl _ _ _; rfl
          have habs_trans : ∀ {u v w : ℕ} (h1 : u = v) (h2 : v = w) (z : topCohomology (MO k N) u),
              Mod2CapProduct.cohomologyCast (topSSet (MO k N)) h2 (Mod2CapProduct.cohomologyCast (topSSet (MO k N)) h1 z) =
                Mod2CapProduct.cohomologyCast (topSSet (MO k N)) (h1.trans h2) z := by rintro _ _ _ rfl rfl _; rfl
          have hcastDeg : ∀ {t₁ t₂ : ℕ} (ht : t₁ = t₂) (y : topRelCohomology (MO k N) {moBasePoint k N} (t₁ + k)),
              (shiftedRelAModule (MO k N) {moBasePoint k N} k).castDeg ht y =
                relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) (congrArg (· + k) ht) y := by
            rintro _ _ rfl _; rfl
          have heAbs_eq : ∀ z : topRelCohomology (MO k N) {moBasePoint k N} (t + k),
              eAbs z = Mod2CapProduct.cohomologyCast (topSSet (MO k N)) (by omega : d - 1 + 1 = d)
                (relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) (d - 1 + 1)
                  (relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
                    (by omega : t + k = d - 1 + 1) z)) := fun z => by
            simp only [eAbs, LinearEquiv.trans_apply, absCastEquiv_eq, relCastEquiv_eq]; rfl
          let u : steenrodDeg (t - nonDyadicMonoDeg ω.1) := f ω
          let z0 : topRelCohomology (MO k N) {moBasePoint k N} (t + k) :=
            relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
              (congrArg (· + k) (show nonDyadicMonoDeg ω.1 + (t - nonDyadicMonoDeg ω.1) = t by have := ω.2; omega))
              (relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
                (by omega : nonDyadicMonoDeg ω.1 + k + (t - nonDyadicMonoDeg ω.1) =
                  nonDyadicMonoDeg ω.1 + (t - nonDyadicMonoDeg ω.1) + k)
                (topRelSteenrodAct (MO k N) {moBasePoint k N} (t - nonDyadicMonoDeg ω.1) (nonDyadicMonoDeg ω.1 + k)
                  u (moBasisClassShifted k N ω.1)))
          have hz_eq : (shiftedRelAModule (MO k N) {moBasePoint k N} k).castDeg
              (show nonDyadicMonoDeg ω.1 + (t - nonDyadicMonoDeg ω.1) = t by have := ω.2; omega)
              ((shiftedRelAModule (MO k N) {moBasePoint k N} k).actA (t - nonDyadicMonoDeg ω.1)
                (nonDyadicMonoDeg ω.1) u (moBasisClassShifted k N ω.1)) = z0 :=
            hcastDeg (show nonDyadicMonoDeg ω.1 + (t - nonDyadicMonoDeg ω.1) = t by have := ω.2; omega) _
          refine (congrArg eAbs hz_eq).trans ((heAbs_eq z0).trans ?_)
          dsimp only [z0]
          rw [moBasisClass, hact_cast, relToAbs_cast_gen, relToAbs_cast_gen, relToAbs_cast_gen, relToAbs_cast_gen,
            habs_trans, habs_trans, habs_trans, habs_trans]
        rw [hLHS_sum, hRHS_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        let m := k + nonDyadicMonoDeg ω.1
        let r := t - nonDyadicMonoDeg ω.1
        let L1 : steenrodDeg r →ₗ[ZMod 2] topCohomology (MO k N) d :=
          ((Mod2CapProduct.cohomologyMap (moSplittingMap k N M ≫ moSplittingProj k M ⟨ω.1, le_trans ω.2 htM⟩) d).comp
            (Mod2CapProduct.cohomologyCast (simplicialEM (ZMod 2) m) (by omega : m + r = d)).toLinearMap).comp
            (serre_KZ2_stable_equiv m r (by omega)).toLinearMap
        let L2 : steenrodDeg r →ₗ[ZMod 2] topCohomology (MO k N) d :=
          ((Mod2CapProduct.cohomologyCast (topSSet (MO k N)) (by omega : m + r = d)).toLinearMap.comp
            (relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) (m + r))).comp
            (LinearMap.flip (topRelSteenrodAct (MO k N) {moBasePoint k N} r m) (moBasisClass k N ω.1))
        suffices hL : L1 = L2 from congrArg (fun φ => φ (f ω)) hL
        refine (admissibleBasis r).ext fun J => ?_
        have hJeq : J.1.sum = r := J.2.2
        have hmc : ∀ {u v : ℕ} (h : u = v) (w : Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) m) u),
            Mod2CapProduct.cohomologyMap (moSplittingMap k N M ≫ moSplittingProj k M ⟨ω.1, le_trans ω.2 htM⟩) v
              (Mod2CapProduct.cohomologyCast (simplicialEM (ZMod 2) m) h w) =
            Mod2CapProduct.cohomologyCast (topSSet (MO k N)) h
              (Mod2CapProduct.cohomologyMap (moSplittingMap k N M ≫ moSplittingProj k M ⟨ω.1, le_trans ω.2 htM⟩) u w) := by
          rintro _ _ rfl _; rfl
        have habs_trans : ∀ {u v w : ℕ} (h1 : u = v) (h2 : v = w) (z : topCohomology (MO k N) u),
            Mod2CapProduct.cohomologyCast (topSSet (MO k N)) h2 (Mod2CapProduct.cohomologyCast (topSSet (MO k N)) h1 z) =
              Mod2CapProduct.cohomologyCast (topSSet (MO k N)) (h1.trans h2) z := by rintro _ _ _ rfl rfl _; rfl
        change Mod2CapProduct.cohomologyMap (moSplittingMap k N M ≫ moSplittingProj k M ⟨ω.1, le_trans ω.2 htM⟩) d
            (Mod2CapProduct.cohomologyCast (simplicialEM (ZMod 2) m) (by omega)
              (serre_KZ2_stable_equiv m r (by omega) (admissibleBasis r J))) =
          Mod2CapProduct.cohomologyCast (topSSet (MO k N)) (by omega)
            (relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) (m + r)
              (topRelSteenrodAct (MO k N) {moBasePoint k N} r m (admissibleBasis r J) (moBasisClass k N ω.1)))
        rw [serre_KZ2_stable_equiv_basis, hmc, hmc, habs_trans, cohomologyMap_ssetSqList,
          ← emFundAbsClass_eq_emFundClass, moSplittingMap_pullback_emFundAbsClass k N M ⟨ω.1, le_trans ω.2 htM⟩]
        have hactJ : ∀ (s : ℕ) (hs : J.1.sum = s) (u : steenrodDeg s) (hu : u.1 = sqMonomial J.1),
            Mod2CapProduct.cohomologyCast (topSSet (MO k N)) (by omega : m + s = d)
              (relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) (m + s)
                (topRelSteenrodAct (MO k N) {moBasePoint k N} s m u (moBasisClass k N ω.1))) =
            Mod2CapProduct.cohomologyCast (topSSet (MO k N)) (by omega : m + J.1.sum = d)
              (ssetSqList (topSSet (MO k N)) J.1 m
                (relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) m (moBasisClass k N ω.1))) := by
          rintro _ rfl u hu
          have hu_eq : u = ⟨sqMonomial J.1, sqMonomial_mem_steenrodDeg J.1⟩ := Subtype.ext hu
          rw [hu_eq, relToAbs_topRelSteenrodAct_sqMonomial]
        exact (hactJ r hJeq (admissibleBasis r J) (by simp [admissibleBasis])).symm
      have hcomp_eq : Mod2CapProduct.cohomologyMap (moSplittingMap k N M) d =
          Φ_MO ∘ (Equiv.ofBijective Φ_EM hΦ_EM_bij).symm := by
        funext x
        have h1 := hcomm ((Equiv.ofBijective Φ_EM hΦ_EM_bij).symm x)
        have h2 : Φ_EM ((Equiv.ofBijective Φ_EM hΦ_EM_bij).symm x) = x :=
          (Equiv.ofBijective Φ_EM hΦ_EM_bij).apply_symm_apply x
        rwa [h2] at h1
      rw [hcomp_eq]
      exact hΦ_MO_bij.comp (Equiv.ofBijective Φ_EM hΦ_EM_bij).symm.bijective

end SplittingCohomologyIso

/-! ### 3. Concrete Non-Vacuous Sanity Check on `MO(2, 5)` -/

/-- Non-vacuous witness on `MO(2, 5)` (`M = 0`): `π_1(MO(2, 5))` vanishes, `π_2(MO(2, 5))` is
2-torsion, `moSplittingMap 2 5 0` induces a mod-2 cohomology bijection in all degrees `d ≤ 2`,
and the degree-2 class is genuinely nonzero. -/
theorem moConnectivityAndSplitting_sanity :
    let ν0 : NonDyadicMonoLe 0 := ⟨0, le_of_eq nonDyadicMonoDeg_zero⟩
    Subsingleton (kanPi (topSSet (MO 2 5)) (topSSetPoint (moBasePoint 2 5)) 1) ∧
    (∀ x : kanPi (topSSet (MO 2 5)) (topSSetPoint (moBasePoint 2 5)) 2,
      letI : SSet.KanComplex (topSSet (MO 2 5)) := topCat_toSSet_kanComplex (TopCat.of (MO 2 5))
      x * x = 1) ∧
    (∀ d ≤ 2, Function.Bijective (Mod2CapProduct.cohomologyMap (moSplittingMap 2 5 0) d)) ∧
    Mod2CapProduct.cohomologyMap (moSplittingMap 2 5 0) (2 + nonDyadicMonoDeg ν0.1)
      (Mod2CapProduct.cohomologyMap (moSplittingProj 2 0 ν0) (2 + nonDyadicMonoDeg ν0.1)
        (emFundAbsClass (2 + nonDyadicMonoDeg ν0.1))) ≠ 0 := by
  refine ⟨mo_kanPi_subsingleton_of_lt (by omega), fun x => mo_kanPi_two_torsion (by omega) (by omega) x,
    fun d hd => moSplittingMap_cohomologyMap_bijective (by omega) (by omega) d hd, ?_⟩
  rw [← cohMap_comp', moSplittingMap_pullback_emFundAbsClass 2 5 0 ⟨0, le_of_eq nonDyadicMonoDeg_zero⟩]
  intro h0
  exact moCohomologyFreeAModule_sanity.2.1 ((relToAbsPointEquiv (MO 2 5) (moBasePoint 2 5) 1).injective
    (h0.trans (map_zero _).symm))

end SymmetryPhysics.Topology.GeometricBordism
