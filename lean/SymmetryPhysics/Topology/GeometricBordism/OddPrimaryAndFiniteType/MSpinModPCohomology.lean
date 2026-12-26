/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPGysinBSO
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPSerreEdge
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.BSpinFibration
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.MSpinFiniteType

/-!
# Odd-Primary Mod-`p` Cohomology of `BSpin`, `MSpin_k`, and Collared Half-Smashes

Computes the odd-primary mod-`p` cohomology of `BSpin(k, N, m)` and `MSpin_k` and establishes
integral and mod-`p` collar-excision comparisons for half-smash products:

1. **`BSpin(k, N, m)` (`bSpin_modP_cohomology_iso`, `bSpin_modP_zero_equiv`, `bSpin_modP_vanish`):**
   the fiber `ℝℙ^{D-1}` (`D = (m + 1) * 2^k`) of `bSpinTrivialFibration` is mod-`p` acyclic in
   `0 < q < D - 1`, so `H^d(BSpin(k, N, m); 𝔽_p) ≃ H^d(Gr̃_k(ℝ^N); 𝔽_p)` for `d < D - 1`.
2. **Pullback orientation and `MSpin_k` (`pullbackTangentialOrientation`, `spinTautOrientation`,
   `mspinIntThomClass`, `mspin_modP_zero_equiv`, `mspin_modP_lt_subsingleton`,
   `mspin_modP_thom_equiv`, `mspin_modP_vanish`):** pulling back `orientedTautOrientation` along
   `spinToOriented` gives the Thom isomorphism `H^{k+d}(MSpin_k; 𝔽_p) ≃ H^d(BSpin_k; 𝔽_p)` and
   shows `H^q(MSpin_k; 𝔽_p) = 0` for `1 ≤ q < k` and `q ∈ {k + 1, k + 2, k + 3, k + 5}`.
3. **Half-smash relative cohomology (`intPointRelAbsEquiv`, `modPPointRelAbsEquiv`,
   `intHalfSmashRelCohEquiv`, `modPHalfSmashRelCohEquiv`):** identifies
   `H^m(X_+ ∧ Y, *; R) ≃ₗ H^m(X × Y, X × {y₀}; R)` for `R = ℤ` and `R = ZMod p` whenever
   `(Y, y₀)` has a `PointedCollar`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators unitInterval Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ModPTopology

open SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology
open SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.HalfSmashKunneth
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPSerre
open SymmetryPhysics.Topology.GeometricBordism.MSpinFiniteType
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Odd-Primary Mod-`p` Cohomology of `BSpin(k, N, m)` -/

section BSpinModP

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- For every odd prime `p`, `k ≥ 1`, `k ≤ N`, and `d < (m + 1) * 2^k - 1`, the forgetful map
`BSpin(k, N, m) → Gr̃_k(ℝ^N)` induces a bijection on `H^d(-; 𝔽_p)`. -/
theorem bSpin_modP_cohomology_iso (hp2 : p ≠ 2) {k N m d : ℕ} (hk : 1 ≤ k)
    (hd : d < bSpinFiberDim k m) :
    Function.Bijective (modPTopCohomologyMap p (spinToOriented k N m).toFun d) := by
  have hdim_pos : 1 ≤ bSpinFiberDim k m := by
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hmul : 2 ≤ (m + 1) * 2 ^ k := by nlinarith
    have hadd := bSpinFiberDim_add_one k m; omega
  let F := topSSet (RealProjManifold (bSpinFiberDim k m))
  let f₀ : F _⦋0⦌ := ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => rpBasepoint _, continuous_const⟩
  have hF0 : ∀ u : ModPCohomology p F 0, u = modPEvalAtBasepoint p f₀ u • modPCohomologyOne p F := fun u => by
    let e := realProj_modP_zero_equiv p (bSpinFiberDim k m) hdim_pos
    apply e.injective; rw [map_smul]
    change e u = modPEvalAtBasepoint p f₀ u • (1 : ZMod p)
    rw [smul_eq_mul, mul_one]; exact Quotient.inductionOn' u fun _ => rfl
  exact modPCohomology_iso_of_simplexTrivial_fiber_acyclic p
    (bSpinTrivialFibration k N m hk) f₀ hF0
    (fun q hq0 hqD => realProj_modP_acyclic p hp2 (bSpinFiberDim k m) hdim_pos (by omega) (by omega)) hd

/-- `H^0(BSpin(k, N, m); 𝔽_p) ≃ₗ[ZMod p] ZMod p` for odd `p`, `k ≥ 5`, `N ≥ k + 6`, sending `1 ↦ 1`. -/
def bSpin_modP_zero_equiv (hp2 : p ≠ 2) {k N m : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    ZMod p ≃ₗ[ZMod p] ModPTopCohomology p (spinStructure k N m).B 0 := by
  have hD : 0 < bSpinFiberDim k m := by
    have h2k : 32 ≤ 2 ^ k := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hadd := bSpinFiberDim_add_one k m; nlinarith
  exact (orientedGr_modP_zero_equiv p hp2 hk hN).trans
    (LinearEquiv.ofBijective _ (bSpin_modP_cohomology_iso p hp2 (by omega) hD))

lemma bSpin_modP_zero_equiv_one (hp2 : p ≠ 2) {k N m : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    bSpin_modP_zero_equiv p hp2 (m := m) hk hN 1 = modPCohomologyOne p (topSSet (spinStructure k N m).B) := by
  change modPTopCohomologyMap p (spinToOriented k N m).toFun 0
    ((1 : ZMod p) • modPCohomologyOne p (topSSet (OrientedGrassmannian k N))) = _
  rw [one_smul]; rfl

/-- `H^d(BSpin(k, N, m); 𝔽_p) = 0` for `d ∈ {1, 2, 3, 5}` (`k ≥ 5`, `N ≥ k + 6`, odd `p`). -/
theorem bSpin_modP_vanish (hp2 : p ≠ 2) {k N m d : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5) :
    Subsingleton (ModPTopCohomology p (spinStructure k N m).B d) := by
  have hD : d < bSpinFiberDim k m := by
    have h2k : 32 ≤ 2 ^ k := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hadd := bSpinFiberDim_add_one k m
    rcases hd with rfl | rfl | rfl | rfl <;> nlinarith
  have hG : Subsingleton (ModPTopCohomology p (OrientedGrassmannian k N) d) :=
    orientedGr_modP_vanish p hp2 hk hN hd
  exact (LinearEquiv.ofBijective _ (bSpin_modP_cohomology_iso p hp2 (by omega) hD)).toEquiv.subsingleton_congr.mp hG

end BSpinModP

/-! ### 2. Pullback Orientation on `BSpin` and Mod-`p` Cohomology of `MSpin_k` -/

section MSpinModP

private def tautFiberCastHomeo {k N : ℕ} {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂) :
    TautFiber k N P₁ ≃ₜ TautFiber k N P₂ :=
  { toFun := cast (congrArg (TautFiber k N) h)
    invFun := cast (congrArg (TautFiber k N) h.symm)
    left_inv := fun v => by subst h; rfl
    right_inv := fun v => by subst h; rfl
    continuous_toFun := by subst h; exact continuous_id
    continuous_invFun := by subst h; exact continuous_id }

private lemma tautFiberCast_nonzero {k N : ℕ} {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂)
    (v : TautFiber k N P₁) : v ≠ 0 → cast (congrArg (TautFiber k N) h) v ≠ 0 := by
  subst h; exact id

private lemma tautFiberCast_add {k N : ℕ} {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂)
    (v w : TautFiber k N P₁) :
    cast (congrArg (TautFiber k N) h) (v + w) =
      cast (congrArg (TautFiber k N) h) v + cast (congrArg (TautFiber k N) h) w := by
  subst h; rfl

private lemma tautFiberCast_smul {k N : ℕ} {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂)
    (c : ℝ) (v : TautFiber k N P₁) :
    cast (congrArg (TautFiber k N) h) (c • v) = c • cast (congrArg (TautFiber k N) h) v := by
  subst h; rfl

private lemma tautFiberCast_cancel {k N : ℕ} {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂)
    (v : TautFiber k N P₁) :
    cast (congrArg (TautFiber k N) h.symm) (cast (congrArg (TautFiber k N) h) v) = v := by
  subst h; rfl

/-- Pull back an orientation of `θ₂.tautBundle` along any `TangentialHom θ₁ θ₂`. -/
def pullbackTangentialOrientation {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N}
    (f : TangentialHom θ₁ θ₂) (O : OrientedVectorBundle k θ₂.tautBundle) :
    OrientedVectorBundle k θ₁.tautBundle where
  ori b :=
    let e := tautFiberCastHomeo (f.map_comp b).symm
    intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := {v | v ≠ 0})
      ⟨e, e.continuous⟩ (fun v hv => tautFiberCast_nonzero (f.map_comp b).symm v hv) k (O.ori (f.toFun b))
  local_compat b₀ := by
    obtain ⟨t, ht_lin, ε, hb₀, hε, hcompat⟩ := O.local_compat (f.toFun b₀)
    let U : Set θ₁.B := f.toFun ⁻¹' t.baseSet
    have hU_open : IsOpen U := t.open_baseSet.preimage f.toFun.continuous
    let toFn : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ₁.tautBundle →
        θ₁.B × EuclideanSpace ℝ (Fin k) :=
      fun x => (x.1, (t (f.liftTotal x)).2)
    let invFn : θ₁.B × EuclideanSpace ℝ (Fin k) →
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ₁.tautBundle :=
      fun p => Bundle.TotalSpace.mk' _ p.1
        (cast (congrArg (TautFiber k N) (f.map_comp p.1)) (t.symm (f.toFun p.1) p.2))
    have hto_cont : ContinuousOn toFn (Bundle.TotalSpace.proj ⁻¹' U) :=
      (FiberBundle.continuous_proj _ _).continuousOn.prodMk
        ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp f.continuous_liftTotal.continuousOn
          fun _ hx => by rw [t.mem_source]; exact hx)
    have hinv_cont : ContinuousOn invFn (U ×ˢ Set.univ) := by
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) θ₁.map).continuousOn_iff]
      refine continuous_fst.continuousOn.prodMk ?_
      have hlift_eq : ∀ p : θ₁.B × EuclideanSpace ℝ (Fin k), p ∈ U ×ˢ Set.univ →
          Bundle.Pullback.lift θ₁.map (invFn p) =
            Bundle.Pullback.lift θ₂.map (t.invFun (f.toFun p.1, p.2)) := fun p hp => by
        have htgt : (f.toFun p.1, p.2) ∈ t.target := by rw [t.target_eq]; exact ⟨hp.1, trivial⟩
        have hmk : Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) (f.toFun p.1) (t.symm (f.toFun p.1) p.2) =
            t.invFun (f.toFun p.1, p.2) :=
          t.injOn (by rw [t.mem_source]; exact hp.1) (t.map_target htgt)
            ((t.apply_mk_symm hp.1 p.2).trans (t.right_inv htgt).symm)
        rw [← hmk]
        exact Bundle.TotalSpace.ext (f.map_comp p.1).symm (cast_heq _ _)
      exact ((Pullback.continuous_lift _ _ θ₂.map).comp_continuousOn
        (t.continuousOn_invFun.comp (f.toFun.continuous.prodMap continuous_id).continuousOn
          fun p hp => by change (f.toFun p.1, p.2) ∈ t.target; rw [t.target_eq]; exact ⟨hp.1, trivial⟩)).congr hlift_eq
    let t' : Bundle.Trivialization (EuclideanSpace ℝ (Fin k))
        (Bundle.TotalSpace.proj : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ₁.tautBundle → θ₁.B) :=
      { toFun := toFn, invFun := invFn
        source := Bundle.TotalSpace.proj ⁻¹' U, target := U ×ˢ Set.univ
        map_source' := fun _ hx => ⟨hx, trivial⟩
        map_target' := fun _ hp => hp.1
        left_inv' := fun x hx => by
          refine Bundle.TotalSpace.ext rfl ?_
          have hts : t.symm (f.toFun x.1) (t (f.liftTotal x)).2 = (f.liftTotal x).2 :=
            t.symm_apply_apply_mk hx (f.liftTotal x).2
          change HEq (cast (congrArg (TautFiber k N) (f.map_comp x.1))
            (t.symm (f.toFun x.1) (t (f.liftTotal x)).2)) x.2
          rw [hts]; exact heq_of_eq (tautFiberCast_cancel (f.map_comp x.1).symm x.2)
        right_inv' := fun p hp => by
          refine Prod.ext rfl ?_
          change (t (f.liftTotal (invFn p))).2 = p.2
          have hlift : f.liftTotal (invFn p) = Bundle.TotalSpace.mk' _ (f.toFun p.1) (t.symm (f.toFun p.1) p.2) :=
            Bundle.TotalSpace.ext rfl (heq_of_eq (tautFiberCast_cancel (f.map_comp p.1) (t.symm (f.toFun p.1) p.2)))
          rw [hlift]; exact congrArg Prod.snd (t.apply_mk_symm hp.1 p.2)
        open_source := hU_open.preimage (FiberBundle.continuous_proj _ _), open_target := hU_open.prod isOpen_univ
        continuousOn_toFun := hto_cont, continuousOn_invFun := hinv_cont
        baseSet := U, open_baseSet := hU_open, source_eq := rfl, target_eq := rfl, proj_toFun := fun _ _ => rfl }
    have ht'_lin : t'.IsLinear ℝ := ⟨fun b hb =>
      { map_add := fun v w =>
          (congrArg (fun u : θ₂.tautBundle (f.toFun b) => (t (Bundle.TotalSpace.mk' _ (f.toFun b) u)).2)
            (tautFiberCast_add (f.map_comp b).symm v w)).trans ((t.linear ℝ hb).map_add _ _)
        map_smul := fun c v =>
          (congrArg (fun u : θ₂.tautBundle (f.toFun b) => (t (Bundle.TotalSpace.mk' _ (f.toFun b) u)).2)
            (tautFiberCast_smul (f.map_comp b).symm c v)).trans ((t.linear ℝ hb).map_smul _ _) }⟩
    refine ⟨t', ht'_lin, ε, hb₀, hε, fun b hb => ?_⟩
    dsimp only
    rw [hcompat (f.toFun b) hb]
    refine (map_zsmul _ ε _).trans (congrArg (ε • ·) ?_)
    let e := tautFiberCastHomeo (f.map_comp b).symm
    exact intTopRelCohomologyMap_comp_eq_rg
      (f := ⟨e, e.continuous⟩) (g := ⟨fun v => eucEquivFin k (t (Bundle.TotalSpace.mk' _ (f.toFun b) v)).2,
        (eucEquivFin k).continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
          (FiberBundle.continuous_totalSpaceMk _ _ (f.toFun b)) fun _ => by rw [t.mem_source]; exact hb)⟩)
      (h := ⟨fun v => eucEquivFin k (t' (Bundle.TotalSpace.mk' _ b v)).2,
        (eucEquivFin k).continuous.comp ((continuous_snd.comp_continuousOn t'.continuousOn_toFun).comp_continuous
          (FiberBundle.continuous_totalSpaceMk _ _ b) fun _ => by rw [t'.mem_source]; exact hb)⟩)
      (hf := fun v hv => tautFiberCast_nonzero (f.map_comp b).symm v hv)
      (hg := fun v hv => (eucEquivFin_nonzero k _).mp ((t.linearEquivAt ℝ (f.toFun b) hb).map_ne_zero_iff.mpr hv))
      (hh := fun v hv => (eucEquivFin_nonzero k _).mp ((t'.linearEquivAt ℝ b hb).map_ne_zero_iff.mpr hv))
      (fun _ => rfl) k (intStdThomClass k)

/-- Canonical orientation on the tautological rank-`k` bundle over `BSpin(k, N, m)`. -/
def spinTautOrientation (k N m : ℕ) : OrientedVectorBundle k (spinStructure k N m).tautBundle :=
  pullbackTangentialOrientation (spinToOriented k N m) (orientedTautOrientation k N)

/-- Integral Thom class `U_ℤ ∈ H^k(MSpin_k; ℤ)` (`k ≥ 1`). -/
def mspinIntThomClass (k : ℕ) (hk : 1 ≤ k) : IntTopCohomology (mspinSpectrum.space k) k :=
  have : CompactSpace (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).B :=
    instCompactSpacePrincipalClassifyingSpace
  intCohomologyCast (topSSet (mspinSpectrum.space k)) (Nat.zero_add k) <|
    intThomSpaceIso (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
      (spinTautOrientation k (mspinAmbientDim k) (mspinSpinorMult k))
      (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm (k := 0) (by omega)
      (intCohomologyOne (topSSet (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).B))

/-- `H^0(MSpin_k; 𝔽_p) ≃ₗ[ZMod p] ZMod p` for every prime `p` and `k ≥ 1`. -/
def mspin_modP_zero_equiv (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) (hk : 1 ≤ k) :
    ModPTopCohomology p (mspinSpectrum.space k) 0 ≃ₗ[ZMod p] ZMod p :=
  modPTopCohomology_zero_equiv_of_joined p (mspinSpectrum.base k) fun x =>
    let ⟨γ⟩ := thomSpace_pathConnected hk (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle x
    ⟨γ.symm⟩

/-- `H^q(MSpin_k; 𝔽_p) = 0` for `1 ≤ q < k` (every prime `p`). -/
theorem mspin_modP_lt_subsingleton (p : ℕ) [Fact (Nat.Prime p)] {k q : ℕ} (hq1 : 1 ≤ q) (hqk : q < k) :
    Subsingleton (ModPTopCohomology p (mspinSpectrum.space k) q) :=
  have : CompactSpace (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).B :=
    instCompactSpacePrincipalClassifyingSpace
  modPThomSpace_lt_subsingleton p (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
    (spinTautOrientation k (mspinAmbientDim k) (mspinSpinorMult k))
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm hq1 hqk

/-- For every odd prime `p` and `k ≥ 5`, `H^k(MSpin_k; 𝔽_p) ≃ₗ[ZMod p] ZMod p`, with `1` mapping
to the mod-`p` reduction of `mspinIntThomClass k`. -/
def mspin_modP_thom_equiv (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (k : ℕ) (hk : 5 ≤ k) :
    ZMod p ≃ₗ[ZMod p] ModPTopCohomology p (mspinSpectrum.space k) k :=
  have : CompactSpace (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).B :=
    instCompactSpacePrincipalClassifyingSpace
  ((bSpin_modP_zero_equiv p hp2 (N := mspinAmbientDim k) (m := mspinSpinorMult k) hk
      (by unfold mspinAmbientDim; omega)).trans
    (modPThomSpaceIso p (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
      (spinTautOrientation k (mspinAmbientDim k) (mspinSpinorMult k))
      (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm (k := 0) (by omega))).trans
    (modPCohomologyCast p _ (Nat.zero_add k))

lemma mspin_modP_thom_equiv_one (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (k : ℕ) (hk : 5 ≤ k) :
    mspin_modP_thom_equiv p hp2 k hk 1 = reduceModP p (topSSet (mspinSpectrum.space k)) k (mspinIntThomClass k (by omega)) := by
  have : CompactSpace (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).B :=
    instCompactSpacePrincipalClassifyingSpace
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : IntTopCohomology (mspinSpectrum.space k) a),
      reduceModP p _ b (intCohomologyCast _ h x) = modPCohomologyCast p _ h (reduceModP p _ a x) := by
    rintro _ _ rfl _; rfl
  let u := intThomSpaceIso (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
    (spinTautOrientation k (mspinAmbientDim k) (mspinSpinorMult k))
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm (k := 0) (by omega)
    (intCohomologyOne (topSSet (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).B))
  have h1 : reduceModP p (topSSet (mspinSpectrum.space k)) k (mspinIntThomClass k (by omega)) =
      modPCohomologyCast p _ (Nat.zero_add k) (reduceModP p _ (0 + k) u) := hcast (Nat.zero_add k) u
  rw [h1]
  have h2 : reduceModP p _ (0 + k) u =
      modPThomSpaceIso p (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
        (spinTautOrientation k (mspinAmbientDim k) (mspinSpinorMult k))
        (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm (k := 0) (by omega)
        (reduceModP p _ 0 (intCohomologyOne _)) :=
    reduceModP_intThomSpaceIso p _ (spinTautOrientation k (mspinAmbientDim k) (mspinSpinorMult k)) _ (by omega) _
  rw [h2]
  change modPCohomologyCast p _ (Nat.zero_add k)
    (modPThomSpaceIso p (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
      (spinTautOrientation k (mspinAmbientDim k) (mspinSpinorMult k)) _ (k := 0) (by omega)
      (bSpin_modP_zero_equiv p hp2 (N := mspinAmbientDim k) (m := mspinSpinorMult k) hk
        (by unfold mspinAmbientDim; omega) 1)) = _
  rw [bSpin_modP_zero_equiv_one]
  congr 2
  exact (congrArg (modPCohomologyMk p _ 0) (Subtype.ext (funext fun _ => (Int.cast_one : ((1 : ℤ) : ZMod p) = 1)))).symm

/-- For every odd prime `p` and `k ≥ 5`, `H^{k+d}(MSpin_k; 𝔽_p) = 0` for `d ∈ {1, 2, 3, 5}`. -/
theorem mspin_modP_vanish (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) {k d : ℕ} (hk : 5 ≤ k)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5) :
    Subsingleton (ModPTopCohomology p (mspinSpectrum.space k) (k + d)) := by
  have : CompactSpace (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).B :=
    instCompactSpacePrincipalClassifyingSpace
  have hB : Subsingleton (ModPTopCohomology p (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).B d) :=
    bSpin_modP_vanish p hp2 (N := mspinAmbientDim k) (m := mspinSpinorMult k) hk
      (by unfold mspinAmbientDim; omega) hd
  let e := (modPThomSpaceIso p (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
    (spinTautOrientation k (mspinAmbientDim k) (mspinSpinorMult k))
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm (k := d) (by omega)).trans
    (modPCohomologyCast p _ (Nat.add_comm d k))
  exact e.toEquiv.subsingleton_congr.mp hB

end MSpinModP

/-! ### 3. Point-Relative and Half-Smash Relative Cohomology Comparisons -/

section HalfSmashRelCoh

/-- For any space `Z`, point `z₀ : Z`, and `m ≥ 1`, `H^m(Z, {z₀}; ℤ) ≃ₗ[ℤ] H^m(Z; ℤ)`. -/
def intPointRelAbsEquiv {Z : Type} [TopologicalSpace Z] (z₀ : Z) {m : ℕ} (hm : 1 ≤ m) :
    IntTopRelCohomology Z {z₀} m ≃ₗ[ℤ] IntTopCohomology Z m := by
  let A := subspaceSubcomplex Z {z₀}
  let ePt : (A : SSet.{0}) ≅ topSSet PUnit.{1} :=
    { hom := { app := fun k => TypeCat.ofHom fun _ => ((TopCat.of PUnit.{1}).toSSetObjEquiv k).symm ⟨fun _ => PUnit.unit, continuous_const⟩
               naturality := fun _ _ _ => by ext _; apply ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective; ext _ }
      inv := { app := fun k => TypeCat.ofHom fun _ => ⟨((TopCat.of Z).toSSetObjEquiv k).symm ⟨fun _ => z₀, continuous_const⟩, by rintro _ ⟨t, rfl⟩; rfl⟩
               naturality := fun _ _ _ => by ext _; apply Subtype.ext; apply ((TopCat.of Z).toSSetObjEquiv _).injective; ext _; rfl }
      hom_inv_id := by
        apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; apply ((TopCat.of Z).toSSetObjEquiv k).injective
        exact ContinuousMap.ext fun t => Eq.symm (s.2 ⟨t, rfl⟩)
      inv_hom_id := by
        apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro _
        apply ((TopCat.of PUnit.{1}).toSSetObjEquiv k).injective; ext _ }
  have hSubA : ∀ n, 0 < n → Subsingleton (IntCohomology (A : SSet.{0}) n) := fun n hn => by
    have hbij : Function.Bijective (intCohomologyMap ePt.hom n) := Function.bijective_iff_has_inverse.mpr ⟨intCohomologyMap ePt.inv n,
      fun x => Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ n) (Subtype.ext (funext fun _ =>
        congrArg α.1 (((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)))),
      fun y => Quotient.inductionOn' y fun α => congrArg (intCohomologyMk _ n) (Subtype.ext (funext fun s =>
        congrArg α.1 (Subtype.ext (((TopCat.of Z).toSSetObjEquiv _).injective (ContinuousMap.ext fun t => Eq.symm (s.2 ⟨t, rfl⟩))))))⟩
    have := intPUnitCohomology_pos_subsingleton n hn
    exact (Equiv.ofBijective _ hbij).subsingleton_congr.mp inferInstance
  have hSurj0 : Function.Surjective (intCohomologyMap A.ι 0) := fun z => Quotient.inductionOn' z fun α => by
    let c : ℤ := α.1 ((ePt.inv.app (op ⦋0⦌)) (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩))
    have hc : (fun _ => c : IntCochain (topSSet Z) 0) ∈ intCocycles _ 0 := by
      change intCoboundary _ 0 (fun _ => c) = 0; funext _; simp [intCoboundary, Fin.sum_univ_two]
    refine ⟨intCohomologyMk _ 0 ⟨fun _ => c, hc⟩, congrArg (intCohomologyMk _ 0) (Subtype.ext (funext fun s => ?_))⟩
    have hs : s = (ePt.inv.app (op ⦋0⦌)) (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩) :=
      Subtype.ext (((TopCat.of Z).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun t => s.2 ⟨t, rfl⟩))
    change c = α.1 s; rw [hs]
  refine LinearEquiv.ofBijective (intRelToAbs (topSSet Z) A m) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rcases ((intPairLES_exact_rel (topSSet Z) A m').symm ▸ hu : u ∈ LinearMap.range (intCoboundaryConnect _ A m')) with ⟨v, rfl⟩
    cases m' with
    | zero => obtain ⟨w, rfl⟩ := hSurj0 v; exact LinearMap.mem_ker.mp ((intPairLES_exact_sub _ A 0).symm ▸ ⟨w, rfl⟩)
    | succ k' => have := hSubA (k' + 1) (by omega); rw [Subsingleton.elim v 0, map_zero]
  · intro y; have := hSubA m (by omega)
    have hmem : y ∈ LinearMap.ker (intCohomologyMap A.ι m) := Subsingleton.elim _ 0
    rw [intPairLES_exact_abs] at hmem; exact hmem

/-- Mod-`p` point-relative isomorphism `H^m(Z, {z₀}; 𝔽_p) ≃ₗ[ZMod p] H^m(Z; 𝔽_p)` (`m ≥ 1`). -/
def modPPointRelAbsEquiv (p : ℕ) [Fact (Nat.Prime p)] {Z : Type} [TopologicalSpace Z]
    (z₀ : Z) {m : ℕ} (hm : 1 ≤ m) :
    ModPTopRelCohomology p Z {z₀} m ≃ₗ[ZMod p] ModPTopCohomology p Z m := by
  let A := subspaceSubcomplex Z {z₀}
  have hbi : ∀ d, 1 ≤ d → Function.Bijective
      (intRelCohomologyMap (𝟙 (topSSet Z)) (A₁ := ⊥) (A₂ := A) (fun _ _ h => False.elim h) d) := fun d hd => by
    have heq : (intRelCohomologyMap (𝟙 (topSSet Z)) (A₁ := ⊥) (A₂ := A) (fun _ _ h => False.elim h) d : _ → _) =
        (intRelCohomologyBotEquiv (topSSet Z) d).symm ∘ intPointRelAbsEquiv z₀ hd := funext fun x =>
      (intRelCohomologyBotEquiv (topSSet Z) d).injective (by
        rw [Function.comp_apply, LinearEquiv.apply_symm_apply]; exact Quotient.inductionOn' x fun _ => rfl)
    rw [heq]; exact (intRelCohomologyBotEquiv (topSSet Z) d).symm.bijective.comp (intPointRelAbsEquiv z₀ hd).bijective
  have hbij := modPRelCohomologyMap_bijective_of_int p (𝟙 (topSSet Z)) (A₁ := ⊥) (A₂ := A)
    (fun _ _ h => False.elim h) m (hbi m hm) (hbi (m + 1) (by omega))
  exact (LinearEquiv.ofBijective _ hbij).trans (modPRelCohomologyBotEquiv p (topSSet Z) m)

/-- Integral half-smash relative cohomology comparison
`H^m(X_+ ∧ Y, *; ℤ) ≃ₗ[ℤ] H^m(X × Y, X × {y₀}; ℤ)` for any `PointedCollar` on `(Y, y₀)`. -/
def intHalfSmashRelCohEquiv (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {y₀ : Y} (c : PointedCollar Y y₀) (m : ℕ) :
    IntTopRelCohomology (HalfSmash X Y y₀) {halfSmashBasepoint X Y y₀} m ≃ₗ[ℤ]
      IntTopRelCohomology (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m := by
  let cH := halfSmashPointedCollar X c
  let q : C(X × Y, HalfSmash X Y y₀) := ⟨fun p => halfSmashMk (y₀ := y₀) p.1 p.2, continuous_halfSmashMk⟩
  have hq_base : Set.MapsTo q (Set.univ ×ˢ ({y₀} : Set Y)) {halfSmashBasepoint X Y y₀} :=
    fun p hp => by change halfSmashMk p.1 p.2 = _; rw [Set.mem_singleton_iff.mp hp.2, halfSmashMk_base]
  let UP : Set (X × Y) := Set.univ ×ˢ c.U
  let ZP : Set (X × Y) := Set.univ ×ˢ c.Z
  have hq_U : Set.MapsTo q UP cH.U := fun p hp x' y' h' =>
    (Quotient.exact h').elim (fun he => by rcases Prod.mk.inj (Sum.inl.inj he) with ⟨_, rfl⟩; exact hp.2)
      fun ⟨h1, _⟩ => by rw [show y' = y₀ from h1]; exact c.Z_sub_U c.base_mem_Z
  have hZP_sub : closure ZP ⊆ interior UP := by
    rw [(isClosed_univ.prod c.isClosed_Z).closure_eq, (isOpen_univ.prod c.isOpen_U).interior_eq]
    exact fun _ ⟨_, hy⟩ => ⟨trivial, c.Z_sub_U hy⟩
  have hZH_sub : closure cH.Z ⊆ interior cH.U := by
    rw [cH.isClosed_Z.closure_eq, cH.isOpen_U.interior_eq]; exact cH.Z_sub_U
  have hBaseP_U : Set.MapsTo (ContinuousMap.id _) (Set.univ ×ˢ ({y₀} : Set Y)) UP :=
    fun p ⟨_, hy⟩ => ⟨trivial, by change p.2 ∈ c.U; rw [Set.mem_singleton_iff.mp hy]; exact c.Z_sub_U c.base_mem_Z⟩
  have hBaseH_U : Set.MapsTo (ContinuousMap.id _) {halfSmashBasepoint X Y y₀} cH.U :=
    fun x hx => by change x ∈ cH.U; rw [Set.mem_singleton_iff.mp hx]; exact cH.Z_sub_U cH.base_mem_Z
  let HP : C(unitInterval × (X × Y), X × Y) :=
    ⟨fun sp => (sp.2.1, c.H (sp.1, sp.2.2)),
      (continuous_fst.comp continuous_snd).prodMk (c.H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  let fP : C(X × Y, X × Y) := ⟨fun p => HP (1, p), HP.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hfP_one : Set.MapsTo fP UP (Set.univ ×ˢ ({y₀} : Set Y)) := fun _ ⟨_, hy⟩ => ⟨trivial, c.H_one_U _ hy⟩
  have hinclP_bij : Function.Bijective (intTopRelCohomologyMap (ContinuousMap.id _) hBaseP_U m) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨intTopRelCohomologyMap fP hfP_one m, fun z => ?_, fun z => ?_⟩
    · have h1 := intTopRelCohomologyMap_comp_eq_rg (f := fP) (g := ContinuousMap.id _) (h := fP)
        (hf := hfP_one) (hg := hBaseP_U) (hh := fun p hp => hBaseP_U (hfP_one hp)) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := UP) (B := UP)
        (f := ContinuousMap.id _) (g := fP) (hf := fun _ h => h) (hg := fun p hp => hBaseP_U (hfP_one hp))
        ⟨⟨HP, fun ⟨_, y⟩ => Prod.ext rfl (c.H_zero y), fun _ => rfl⟩, fun s _ ⟨_, hy⟩ => ⟨trivial, c.H_maps_U s _ hy⟩⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
    · have h1 := intTopRelCohomologyMap_comp_eq_rg (f := ContinuousMap.id _) (g := fP) (h := fP)
        (hf := hBaseP_U) (hg := hfP_one) (hh := fun p ⟨_, hy⟩ => ⟨trivial, by change c.H (1, p.2) = y₀; rw [Set.mem_singleton_iff.mp hy, c.H_base]⟩) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := Set.univ ×ˢ {y₀}) (B := Set.univ ×ˢ {y₀})
        (f := ContinuousMap.id _) (g := fP) (hf := fun _ h => h)
        (hg := fun p ⟨_, hy⟩ => ⟨trivial, by change c.H (1, p.2) = y₀; rw [Set.mem_singleton_iff.mp hy, c.H_base]⟩)
        ⟨⟨HP, fun ⟨_, y⟩ => Prod.ext rfl (c.H_zero y), fun _ => rfl⟩,
          fun s p ⟨_, hy⟩ => ⟨trivial, by change c.H (s, p.2) = y₀; rw [Set.mem_singleton_iff.mp hy, c.H_base]⟩⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
  let fH : C(HalfSmash X Y y₀, HalfSmash X Y y₀) :=
    ⟨fun x => cH.H (1, x), cH.H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hfH_one : Set.MapsTo fH cH.U {halfSmashBasepoint X Y y₀} := fun x hx => cH.H_one_U x hx
  have hinclH_bij : Function.Bijective (intTopRelCohomologyMap (ContinuousMap.id _) hBaseH_U m) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨intTopRelCohomologyMap fH hfH_one m, fun z => ?_, fun z => ?_⟩
    · have h1 := intTopRelCohomologyMap_comp_eq_rg (f := fH) (g := ContinuousMap.id _) (h := fH)
        (hf := hfH_one) (hg := hBaseH_U) (hh := fun x hx => hBaseH_U (hfH_one hx)) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := cH.U) (B := cH.U)
        (f := ContinuousMap.id _) (g := fH) (hf := fun _ h => h) (hg := fun x hx => hBaseH_U (hfH_one hx))
        ⟨⟨cH.H, cH.H_zero, fun _ => rfl⟩, cH.H_maps_U⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
    · have h1 := intTopRelCohomologyMap_comp_eq_rg (f := ContinuousMap.id _) (g := fH) (h := fH)
        (hf := hBaseH_U) (hg := hfH_one) (hh := fun x hx => by change cH.H (1, x) = _; rw [Set.mem_singleton_iff.mp hx, cH.H_base]) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := {halfSmashBasepoint X Y y₀}) (B := {halfSmashBasepoint X Y y₀})
        (f := ContinuousMap.id _) (g := fH) (hf := fun _ h => h)
        (hg := fun x hx => by change cH.H (1, x) = _; rw [Set.mem_singleton_iff.mp hx, cH.H_base])
        ⟨⟨cH.H, cH.H_zero, fun _ => rfl⟩, fun s x hx => by change cH.H (s, x) = _; rw [Set.mem_singleton_iff.mp hx, cH.H_base]⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
  let qExc : ↥(ZPᶜ) → ↥(cH.Zᶜ) := fun p => ⟨q p.1, fun h => p.2 ⟨trivial, h p.1.1 p.1.2 rfl⟩⟩
  have hqExc_bij : Function.Bijective qExc :=
    ⟨fun ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨_, _⟩, _⟩ hab => Subtype.ext <|
      (Quotient.exact (congrArg Subtype.val hab)).elim (fun heq => by cases heq; rfl)
        fun ⟨h1, _⟩ => False.elim (h₁ ⟨trivial, (show y₁ = y₀ from h1) ▸ c.base_mem_Z⟩),
     fun ⟨w, hw⟩ => Quotient.inductionOn w (fun a ha => match a with
       | Sum.inr _ => False.elim (ha cH.base_mem_Z)
       | Sum.inl ⟨x, y⟩ => ⟨⟨(x, y), fun ⟨_, hy⟩ => ha fun _ y' h' =>
           (Quotient.exact h').elim (fun heq => by cases heq; exact hy) fun ⟨h1, _⟩ => (show y' = y₀ from h1) ▸ c.base_mem_Z⟩, rfl⟩) hw⟩
  have hqExc_open : IsOpenMap qExc := fun V hV => by
    obtain ⟨W, hW_open, hWV⟩ := isOpen_induced_iff.mp hV
    have hH_open : IsOpen (q '' (W ∩ ZPᶜ)) := by
      change IsOpen (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' _); rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
      · have hpre : Sum.inl ⁻¹' (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' (q '' (W ∩ ZPᶜ))) = W ∩ ZPᶜ := Set.ext fun ⟨x, y⟩ =>
          ⟨fun ⟨⟨_, _⟩, ⟨hW', hZ'⟩, h'⟩ => (Quotient.exact h').elim (fun heq => by cases heq; exact ⟨hW', hZ'⟩)
              fun ⟨h1, _⟩ => False.elim (hZ' ⟨trivial, (show _ = y₀ from h1) ▸ c.base_mem_Z⟩), fun h => ⟨(x, y), h, rfl⟩⟩
        convert hW_open.inter (isClosed_univ.prod c.isClosed_Z).isOpen_compl; exact hpre
      · convert isOpen_empty; ext _
        exact iff_of_false (fun ⟨⟨x, y⟩, ⟨_, hZ⟩, h⟩ => hZ ⟨trivial, ((halfSmashMk_eq_basepoint_iff x y).mp h) ▸ c.base_mem_Z⟩) id
    refine isOpen_induced_iff.mpr ⟨q '' (W ∩ ZPᶜ), hH_open, Set.ext fun ⟨w, _⟩ =>
      ⟨fun ⟨p, ⟨hpW, hpZ⟩, hp⟩ => ⟨⟨p, hpZ⟩, by rw [← hWV]; exact hpW, Subtype.ext hp⟩,
       fun ⟨⟨p, hpZ⟩, hpV, hp⟩ => ⟨p, ⟨by rw [← hWV] at hpV; exact hpV, hpZ⟩, congrArg Subtype.val hp⟩⟩⟩
  let eExc := (Equiv.ofBijective qExc hqExc_bij).toHomeomorphOfContinuousOpen ((q.continuous.comp continuous_subtype_val).subtype_mk _) hqExc_open
  have heExc : ∀ p : ↥(ZPᶜ), p ∈ Subtype.val ⁻¹' UP ↔ eExc p ∈ Subtype.val ⁻¹' cH.U :=
    fun p => ⟨fun hp => hq_U hp, fun hp => ⟨trivial, hp p.1.1 p.1.2 rfl⟩⟩
  have hqU_bij : Function.Bijective (intTopRelCohomologyMap q hq_U m) := by
    have hexc_apply : ∀ {T : Type} [TopologicalSpace T] {A Z : Set T} (hZA : closure Z ⊆ interior A) (z : IntTopRelCohomology T A m),
        intTopRelCohomology_excision hZA m z =
          intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m z :=
      fun _ z => Quotient.inductionOn' z fun _ => rfl
    have hsq : ∀ z, intTopRelCohomology_excision hZP_sub m (intTopRelCohomologyMap q hq_U m z) =
        intTopPairHomeomorphEquiv eExc heExc m (intTopRelCohomology_excision hZH_sub m z) := fun z => by
      rw [hexc_apply, hexc_apply]
      change intTopRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m (intTopRelCohomologyMap q hq_U m z) =
        intTopRelCohomologyMap ⟨eExc, eExc.continuous⟩ (fun p hp => (heExc p).mp hp) m (intTopRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m z)
      exact (intTopRelCohomologyMap_comp_eq_rg (h := q.comp ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun _ h => hq_U h) (fun _ => rfl) m z).trans
        (intTopRelCohomologyMap_comp_eq_rg (h := q.comp ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun _ h => hq_U h) (fun _ => rfl) m z).symm
    have hcomp : (intTopRelCohomologyMap q hq_U m : _ → _) =
        (intTopRelCohomology_excision hZP_sub m).symm ∘ intTopPairHomeomorphEquiv eExc heExc m ∘ intTopRelCohomology_excision hZH_sub m :=
      funext fun z => (intTopRelCohomology_excision hZP_sub m).injective (by simp [hsq z])
    rw [hcomp]; exact (intTopRelCohomology_excision hZP_sub m).symm.bijective.comp
      ((intTopPairHomeomorphEquiv eExc heExc m).bijective.comp (intTopRelCohomology_excision hZH_sub m).bijective)
  let eH := LinearEquiv.ofBijective (intTopRelCohomologyMap (ContinuousMap.id _) hBaseH_U m) hinclH_bij
  have hq_bij : Function.Bijective (intTopRelCohomologyMap q hq_base m) := by
    have hsq : ∀ z, intTopRelCohomologyMap q hq_base m (eH z) = intTopRelCohomologyMap (ContinuousMap.id _) hBaseP_U m (intTopRelCohomologyMap q hq_U m z) := fun z =>
      (intTopRelCohomologyMap_comp_eq_rg (f := q) (g := ContinuousMap.id _) (h := q) (hf := hq_base) (hg := hBaseH_U) (hh := fun _ h => hBaseH_U (hq_base h)) (fun _ => rfl) m z).trans
        (intTopRelCohomologyMap_comp_eq_rg (f := ContinuousMap.id _) (g := q) (h := q) (hf := hBaseP_U) (hg := hq_U) (hh := fun _ h => hBaseH_U (hq_base h)) (fun _ => rfl) m z).symm
    have hcomp : (intTopRelCohomologyMap q hq_base m : _ → _) = intTopRelCohomologyMap (ContinuousMap.id _) hBaseP_U m ∘ intTopRelCohomologyMap q hq_U m ∘ eH.symm :=
      funext fun z => by simpa using hsq (eH.symm z)
    rw [hcomp]; exact hinclP_bij.comp (hqU_bij.comp eH.symm.bijective)
  exact LinearEquiv.ofBijective (intTopRelCohomologyMap q hq_base m) hq_bij

/-- Mod-`p` half-smash relative cohomology comparison
`H^m(X_+ ∧ Y, *; 𝔽_p) ≃ₗ[ZMod p] H^m(X × Y, X × {y₀}; 𝔽_p)` via the Bockstein five lemma. -/
def modPHalfSmashRelCohEquiv (p : ℕ) [Fact (Nat.Prime p)] (X : Type) [TopologicalSpace X]
    {Y : Type} [TopologicalSpace Y] {y₀ : Y} (c : PointedCollar Y y₀) (m : ℕ) :
    ModPTopRelCohomology p (HalfSmash X Y y₀) {halfSmashBasepoint X Y y₀} m ≃ₗ[ZMod p]
      ModPTopRelCohomology p (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m :=
  let q : C(X × Y, HalfSmash X Y y₀) := ⟨fun p => halfSmashMk (y₀ := y₀) p.1 p.2, continuous_halfSmashMk⟩
  have hq : Set.MapsTo q (Set.univ ×ˢ ({y₀} : Set Y)) {halfSmashBasepoint X Y y₀} :=
    fun p hp => by change halfSmashMk p.1 p.2 = _; rw [Set.mem_singleton_iff.mp hp.2, halfSmashMk_base]
  LinearEquiv.ofBijective (modPTopRelCohomologyMap p q hq m)
    (modPRelCohomologyMap_bijective_of_int p _ _ m
      (intHalfSmashRelCohEquiv X c m).bijective (intHalfSmashRelCohEquiv X c (m + 1)).bijective)

end HalfSmashRelCoh

/-- Concrete non-vacuous sanity check at `p = 3`, `k = 8`: `H^8(MSpin_8; 𝔽_3) ≃ₗ 𝔽_3` and
`H^9(MSpin_8; 𝔽_3) = H^{13}(MSpin_8; 𝔽_3) = 0`. -/
theorem mspinModPCohomology_sanity :
    Nonempty (ZMod 3 ≃ₗ[ZMod 3] ModPTopCohomology 3 (mspinSpectrum.space 8) 8) ∧
    Subsingleton (ModPTopCohomology 3 (mspinSpectrum.space 8) 9) ∧
    Subsingleton (ModPTopCohomology 3 (mspinSpectrum.space 8) 13) :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ⟨⟨mspin_modP_thom_equiv 3 (by decide) 8 (by omega)⟩,
   mspin_modP_vanish 3 (by decide) (k := 8) (d := 1) (by omega) (Or.inl rfl),
   mspin_modP_vanish 3 (by decide) (k := 8) (d := 5) (by omega) (Or.inr (Or.inr (Or.inr rfl)))⟩

end SymmetryPhysics.Topology.GeometricBordism.ModPTopology
