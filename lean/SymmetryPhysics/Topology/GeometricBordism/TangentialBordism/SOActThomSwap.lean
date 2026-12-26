/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.MOStabilizationHomotopy
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.HalfSmash
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.SOEquivariantStructure

/-!
# Ambient `SO(N)` Actions on `Mθ` / `X_+ ∧ Mθ` and Coordinate-Swap Rotation

Provides the ambient `SO(N)`-equivariant Thom action and coordinate-swap rotation used to bridge
spectrum structure maps with geometric codimension-1 stabilization:

1. **Ambient `SO(N)` Thom & half-smash actions (`soActThom`, `soActHalfSmash`):**
   for any `[SOEquivariantStructure θ]` and continuous path `γ : C(I, SO(N))` with `γ 0 = 1`,
   `soActThom (γ 1)` and `soActHalfSmash (γ 1)` are pointed-homotopic to the identity and induce
   the identity on `PointedHomotopyGroup` (`inducedAddHom_soActThom_eq_id`,
   `inducedAddHom_soActHalfSmash_eq_id`).
2. **Coordinate-swap rotation (`stabSwapRot`, `stabSwapRotPath`):**
   planar rotation in `SO(N')` sending `e_N ↦ e_{n+k}` while fixing coordinates `< n + k`,
   mapping `snocPad hNN' (padVec hN v) u` to `padVec hN' (snocCLM (v, u))`
   (`stabSwapRot_snocPad_padVec`) and conjugating `padGr hNN' (stabilizeGr (normalGaussMap e x))`
   to `normalGaussMap (padVec ∘ e) x` (`stabSwapRot_smul_normalGaussMap`).
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Topology Topology.Homotopy Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Ambient `SO(N)` Actions on `Mθ` and `HalfSmash X (Mθ θ)` -/

section SOAction

/-- Action of `SO(N)` on `ℝ^N` by matrix-vector multiplication. -/
def soActVec {N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm (A.1 *ᵥ v)

lemma norm_soActVec {N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : ‖soActVec A v‖ = ‖v‖ := by
  have hsq : ‖soActVec A v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change star (A.1 *ᵥ (v : Fin N → ℝ)) ⬝ᵥ (A.1 *ᵥ (v : Fin N → ℝ)) =
      star (v : Fin N → ℝ) ⬝ᵥ (v : Fin N → ℝ)
    simp only [star_trivial]
    have hAA : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp A.2.1
    calc (A.1 *ᵥ (v : Fin N → ℝ)) ⬝ᵥ (A.1 *ᵥ (v : Fin N → ℝ))
        = (A.1 *ᵥ (v : Fin N → ℝ)) ᵥ* A.1 ⬝ᵥ (v : Fin N → ℝ) := Matrix.dotProduct_mulVec _ _ _
      _ = (A.1ᵀ *ᵥ (A.1 *ᵥ (v : Fin N → ℝ))) ⬝ᵥ (v : Fin N → ℝ) := by rw [Matrix.mulVec_transpose]
      _ = ((A.1ᵀ * A.1) *ᵥ (v : Fin N → ℝ)) ⬝ᵥ (v : Fin N → ℝ) := by rw [Matrix.mulVec_mulVec]
      _ = (v : Fin N → ℝ) ⬝ᵥ (v : Fin N → ℝ) := by rw [hAA, Matrix.one_mulVec]
  nlinarith [norm_nonneg (soActVec A v), norm_nonneg v]

lemma soActVec_one {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : soActVec 1 v = v :=
  PiLp.ext fun i => by change ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) i = v i; simp

lemma soActVec_mem_taut {k N : ℕ} {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) (b : θ.B) (v : EuclideanSpace ℝ (Fin N))
    (hv : (θ.map b).1 *ᵥ v = (v : Fin N → ℝ)) :
    (θ.map (SOEquivariantStructure.act A b)).1 *ᵥ soActVec A v = (soActVec A v : Fin N → ℝ) := by
  rw [SOEquivariantStructure.map_act]
  change (A.1 * (θ.map b).1 * A.1ᵀ) *ᵥ (A.1 *ᵥ v) = A.1 *ᵥ v
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp A.2.1, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv]

/-- Continuous 1-parameter `SO(N)`-action on `Mθ θ` along a path `γ : C(I, SO(N))`. -/
def soActThomPath {k N : ℕ} {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    (γ : C(I, Matrix.specialOrthogonalGroup (Fin N) ℝ)) : C(I × Mθ θ, Mθ θ) := by
  let raw : (DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle ⊕ PUnit.{1}) × I → Mθ θ := fun p =>
    match p.1 with
    | Sum.inr _ => mthetaBase θ
    | Sum.inl q => thomMk ⟨Bundle.TotalSpace.mk (SOEquivariantStructure.act (γ p.2) q.1.1)
        ⟨soActVec (γ p.2) q.1.2.1, soActVec_mem_taut (γ p.2) q.1.1 q.1.2.1 q.1.2.2⟩,
        by change ‖soActVec (γ p.2) q.1.2.1‖ ≤ 1; rw [norm_soActVec]; exact q.2⟩
  have hdisk : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × I =>
      raw (Sum.inl p.1, p.2)) := by
    refine continuous_thomMk.comp (Continuous.subtype_mk ?_ _)
    rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) θ.map).continuous_iff]
    have hproj : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × I => p.1.1.1) :=
      (Pullback.continuous_proj _ _ θ.map).comp (continuous_subtype_val.comp continuous_fst)
    have hv : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × I => p.1.1.2.1) :=
      continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
        ((Pullback.continuous_lift _ _ θ.map).comp (continuous_subtype_val.comp continuous_fst)))
    have hact : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × I =>
        SOEquivariantStructure.act (γ p.2) p.1.1.1) :=
      (SOEquivariantStructure.continuous_act (θ := θ)).comp ((γ.continuous.comp continuous_snd).prodMk hproj)
    have hmat : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × I => (γ p.2).1) :=
      (continuous_subtype_val : Continuous fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ => A.1).comp
        (γ.continuous.comp continuous_snd)
    refine hact.prodMk ?_
    rw [(isInducing_tautEmbed k N).continuous_iff]
    refine (θ.map.continuous.comp hact).prodMk <| (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp <|
      continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp hmat)).mul
          ((EuclideanSpace.proj j).continuous.comp hv)
  have hraw : Continuous raw := by
    let e : (DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle ⊕ PUnit.{1}) × I ≃ₜ
        (DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × I) ⊕ (PUnit.{1} × I) :=
      Homeomorph.sumProdDistrib
    have hcomp : Continuous (raw ∘ e.symm) := (hdisk.sumElim continuous_const).congr fun x => by cases x <;> rfl
    simpa [Function.comp_def] using hcomp.comp e.continuous
  have hresp : ∀ (t : I) o₁ o₂, (thomSetoid (EuclideanSpace ℝ (Fin k)) θ.tautBundle).r o₁ o₂ →
      raw (o₁, t) = raw (o₂, t) := fun t o₁ o₂ h => by
    rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · have hbd : ∀ o, isThomBoundary o → raw (o, t) = mthetaBase θ := fun o ho => by
        cases o with
        | inr _ => rfl
        | inl q =>
          apply thomMk_eq_basepoint_of_norm_eq_one
          change ‖soActVec (γ t) q.1.2.1‖ = 1; rw [norm_soActVec]; exact ho
      rw [hbd o₁ h₁, hbd o₂ h₂]
  have hl : Continuous (fun p : Mθ θ × I => Quotient.liftOn p.1 (fun o => raw (o, p.2)) (hresp p.2)) :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_left hraw
  exact ⟨fun p => Quotient.liftOn p.2 (fun o => raw (o, p.1)) (hresp p.1),
    hl.comp (continuous_snd.prodMk continuous_fst)⟩

/-- Pointed continuous `SO(N)`-action on `Mθ θ`. -/
def soActThom {k N : ℕ} {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) : C(Mθ θ, Mθ θ) :=
  (soActThomPath (ContinuousMap.const I A)).comp
    ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩

@[simp] lemma soActThom_base {k N : ℕ} {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) : soActThom (θ := θ) A (mthetaBase θ) = mthetaBase θ := rfl

lemma soActThom_one {k N : ℕ} {θ : TangentialStructure k N} [SOEquivariantStructure θ] (z : Mθ θ) :
    soActThom (θ := θ) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ) z = z := by
  have hheq : ∀ {b₁ b₂ : θ.B} (hb : b₁ = b₂) (v₁ : θ.tautBundle b₁) (v₂ : θ.tautBundle b₂),
      v₁.1 = v₂.1 → HEq v₁ v₂ := by rintro _ _ rfl _ _ h; exact heq_of_eq (Subtype.ext h)
  induction z using Quotient.inductionOn with | h o => cases o with
  | inr _ => rfl
  | inl q =>
    refine congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext (SOEquivariantStructure.one_act q.1.1) ?_))
    exact hheq (SOEquivariantStructure.one_act q.1.1) _ _ (soActVec_one q.1.2.1)

/-- Pointed continuous `SO(N)`-action on `HalfSmash X (Mθ θ)`. -/
def soActHalfSmash {k N : ℕ} {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X] (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    C(HalfSmash X (Mθ θ) (mthetaBase θ), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
  halfSmashMap (ContinuousMap.id X) (soActThom A) (soActThom_base A)

@[simp] lemma soActHalfSmash_base {k N : ℕ} {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X] (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    soActHalfSmash (θ := θ) (X := X) A (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) =
      halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := rfl

/-- Any path `γ : I → SO(N)` starting at `1` induces the identity on `π_m(Mθ θ)`. -/
theorem inducedAddHom_soActThom_eq_id (m : ℕ) [Nonempty (Fin m)] {k N : ℕ}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    (γ : C(I, Matrix.specialOrthogonalGroup (Fin N) ℝ)) (h0 : γ 0 = 1) :
    inducedAddHom m (soActThom (θ := θ) (γ 1)) (soActThom_base (θ := θ) (γ 1)) = AddMonoidHom.id _ := by
  have hhom : ContinuousMap.HomotopyRel (ContinuousMap.id (Mθ θ)) (soActThom (θ := θ) (γ 1)) {mthetaBase θ} :=
    { toContinuousMap := soActThomPath (θ := θ) γ
      map_zero_left := fun z => by
        change soActThomPath (θ := θ) γ (0, z) = z
        have : soActThomPath (θ := θ) γ (0, z) = soActThom (θ := θ) (γ 0) z := by
          induction z using Quotient.inductionOn with | h o => cases o <;> rfl
        rw [this, h0, soActThom_one]
      map_one_left := fun z => by
        induction z using Quotient.inductionOn with | h o => cases o <;> rfl
      prop' := fun _ _ hz => by cases hz; rfl }
  have hid : inducedAddHom (x₀ := mthetaBase θ) (y₀ := mthetaBase θ) m (ContinuousMap.id (Mθ θ)) rfl =
      AddMonoidHom.id (PointedHomotopyGroup m (Mθ θ) (mthetaBase θ)) := by
    ext α; rcases α with α; refine Quotient.inductionOn α fun _ => rfl
  rw [← hid]
  exact (inducedAddHom_eq_of_homotopicRel m rfl (soActThom_base (θ := θ) (γ 1)) ⟨hhom⟩).symm

/-- Any path `γ : I → SO(N)` starting at `1` induces the identity on `π_m(X_+ ∧ Mθ)`. -/
theorem inducedAddHom_soActHalfSmash_eq_id (m : ℕ) [Nonempty (Fin m)] {k N : ℕ}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (γ : C(I, Matrix.specialOrthogonalGroup (Fin N) ℝ)) (h0 : γ 0 = 1) :
    inducedAddHom m (soActHalfSmash (θ := θ) (X := X) (γ 1)) (soActHalfSmash_base (θ := θ) (X := X) (γ 1)) =
      AddMonoidHom.id _ := by
  have hcont : Continuous (fun p : I × HalfSmash X (Mθ θ) (mthetaBase θ) =>
      halfSmashMap (y₂ := mthetaBase θ) (ContinuousMap.id X)
        ⟨fun z => soActThomPath (θ := θ) γ (p.1, z),
          (soActThomPath (θ := θ) γ).continuous.comp (continuous_const.prodMk continuous_id)⟩
        rfl p.2) := by
    let raw : ((X × Mθ θ) ⊕ PUnit.{1}) × I → HalfSmash X (Mθ θ) (mthetaBase θ) := fun q =>
      match q.1 with
      | Sum.inr _ => halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
      | Sum.inl xy => halfSmashMk xy.1 (soActThomPath (θ := θ) γ (q.2, xy.2))
    let e : ((X × Mθ θ) ⊕ PUnit.{1}) × I ≃ₜ ((X × Mθ θ) × I) ⊕ (PUnit.{1} × I) :=
      Homeomorph.sumProdDistrib
    have hraw : Continuous raw := by
      have h1 : Continuous (fun q : (X × Mθ θ) × I =>
          halfSmashMk (y₀ := mthetaBase θ) q.1.1 (soActThomPath (θ := θ) γ (q.2, q.1.2))) :=
        continuous_halfSmashMk.comp ((continuous_fst.comp continuous_fst).prodMk
          ((soActThomPath (θ := θ) γ).continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
      have hcomp : Continuous (raw ∘ e.symm) := (h1.sumElim continuous_const).congr fun x => by cases x <;> rfl
      simpa [Function.comp_def] using hcomp.comp e.continuous
    have hl : Continuous (fun p : HalfSmash X (Mθ θ) (mthetaBase θ) × I =>
        Quotient.liftOn p.1 (fun o => raw (o, p.2)) fun o₁ o₂ h => by
          rcases h with rfl | ⟨h₁, h₂⟩
          · rfl
          · have hbd : ∀ o, isHalfSmashBase (mthetaBase θ) o →
                raw (o, p.2) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun o ho => by
              cases o with
              | inr _ => rfl
              | inl xy =>
                change halfSmashMk xy.1 (soActThomPath (θ := θ) γ (p.2, xy.2)) = _
                have : xy.2 = mthetaBase θ := ho; rw [this]; exact halfSmashMk_base xy.1
            rw [hbd o₁ h₁, hbd o₂ h₂]) :=
      isQuotientMap_quotient_mk'.continuous_lift_prod_left hraw
    exact (hl.comp (continuous_snd.prodMk continuous_fst)).congr fun ⟨t, z⟩ => by
      induction z using Quotient.inductionOn with | h o => cases o <;> rfl
  have hhom : ContinuousMap.HomotopyRel (ContinuousMap.id (HalfSmash X (Mθ θ) (mthetaBase θ)))
      (soActHalfSmash (θ := θ) (X := X) (γ 1)) {halfSmashBasepoint X (Mθ θ) (mthetaBase θ)} :=
    { toFun := fun p => halfSmashMap (y₂ := mthetaBase θ) (ContinuousMap.id X)
        ⟨fun z => soActThomPath (θ := θ) γ (p.1, z),
          (soActThomPath (θ := θ) γ).continuous.comp (continuous_const.prodMk continuous_id)⟩
        rfl p.2
      continuous_toFun := hcont
      map_zero_left := fun z => by
        induction z using Quotient.inductionOn with | h o => cases o with
        | inr _ => rfl
        | inl xy =>
          change halfSmashMk xy.1 (soActThomPath (θ := θ) γ (0, xy.2)) = halfSmashMk xy.1 xy.2
          have h0z : soActThomPath (θ := θ) γ (0, xy.2) = soActThom (θ := θ) (γ 0) xy.2 := by
            induction xy.2 using Quotient.inductionOn with | h o' => cases o' <;> rfl
          rw [h0z, h0, soActThom_one]
      map_one_left := fun z => by
        induction z using Quotient.inductionOn with | h o => cases o with
        | inr _ => rfl
        | inl xy =>
          change halfSmashMk xy.1 (soActThomPath (θ := θ) γ (1, xy.2)) = halfSmashMk xy.1 (soActThom (θ := θ) (γ 1) xy.2)
          exact congrArg (halfSmashMk xy.1) (by induction xy.2 using Quotient.inductionOn with | h o' => cases o' <;> rfl)
      prop' := fun _ _ hz => by rw [Set.mem_singleton_iff.mp hz]; rfl }
  have hid : inducedAddHom (x₀ := halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
      (y₀ := halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) m
      (ContinuousMap.id (HalfSmash X (Mθ θ) (mthetaBase θ))) rfl =
      AddMonoidHom.id (PointedHomotopyGroup m (HalfSmash X (Mθ θ) (mthetaBase θ))
        (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) := by
    ext α; rcases α with α; refine Quotient.inductionOn α fun _ => rfl
  rw [← hid]
  exact (inducedAddHom_eq_of_homotopicRel m rfl (soActHalfSmash_base (θ := θ) (X := X) (γ 1)) ⟨hhom⟩).symm

end SOAction

/-! ### 2. Coordinate-Swap Planar Rotation `stabSwapRot` and Normal Gauss Map Conjugation -/

section SwapRotation

/-- Continuous path in `SO(N')` from `1` to the rotation swapping `e_N ↦ e_{n+k}` while fixing
coordinates `< n + k`. -/
def stabSwapRotPath {n k N N' : ℕ} (_hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    C(I, Matrix.specialOrthogonalGroup (Fin N') ℝ) :=
  if hlt : n + k < N then
    have hne : (⟨n + k, by omega⟩ : Fin N') ≠ ⟨N, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    ⟨fun t => planarRot ⟨n + k, by omega⟩ ⟨N, by omega⟩ hne (-(Real.pi / 2) * t.1),
      (continuous_planarRot ⟨n + k, by omega⟩ ⟨N, by omega⟩ hne).comp (continuous_const.mul continuous_subtype_val)⟩
  else ContinuousMap.const I 1

/-- Endpoint rotation `stabSwapRot hN hNN' ∈ SO(N')` sending `e_N ↦ e_{n+k}` and fixing `< n + k`. -/
def stabSwapRot {n k N N' : ℕ} (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    Matrix.specialOrthogonalGroup (Fin N') ℝ := stabSwapRotPath hN hNN' 1

lemma stabSwapRotPath_zero {n k N N' : ℕ} (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    stabSwapRotPath hN hNN' 0 = 1 := by
  unfold stabSwapRotPath; split_ifs with hlt
  · have hne : (⟨n + k, by omega⟩ : Fin N') ≠ ⟨N, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    change planarRot ⟨n + k, by omega⟩ ⟨N, by omega⟩ hne (-(Real.pi / 2) * 0) = 1
    rw [mul_zero, planarRot_zero]
  · rfl

lemma stabSwapRot_mulVec {n k N N' : ℕ} (hN : n + k ≤ N) (hNN' : N + 1 ≤ N')
    (w : EuclideanSpace ℝ (Fin N')) (a : Fin N') :
    ((stabSwapRot hN hNN').1 *ᵥ w) a =
      if hlt : n + k < N then
        if a.1 = n + k then w ⟨N, by omega⟩
        else if a.1 = N then -(w ⟨n + k, by omega⟩)
        else w a
      else w a := by
  unfold stabSwapRot stabSwapRotPath
  by_cases hlt : n + k < N
  · rw [dif_pos hlt, dif_pos hlt]
    have hne : (⟨n + k, by omega⟩ : Fin N') ≠ ⟨N, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    change (planarRotMat ⟨n + k, by omega⟩ ⟨N, by omega⟩ (-(Real.pi / 2) * 1) *ᵥ w) a = _
    rw [mul_one, planarRotMat_mulVec _ _ hne, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    by_cases ha1 : a.1 = n + k
    · have ha1' : a = ⟨n + k, by omega⟩ := Fin.ext ha1
      rw [if_pos ha1', if_pos ha1]; ring
    · have ha1' : a ≠ ⟨n + k, by omega⟩ := fun h => ha1 (congrArg Fin.val h)
      by_cases ha2 : a.1 = N
      · have ha2' : a = ⟨N, by omega⟩ := Fin.ext ha2
        rw [if_neg ha1', if_pos ha2', if_neg ha1, if_pos ha2]; ring
      · have ha2' : a ≠ ⟨N, by omega⟩ := fun h => ha2 (congrArg Fin.val h)
        rw [if_neg ha1', if_neg ha2', if_neg ha1, if_neg ha2]
  · rw [dif_neg hlt, dif_neg hlt]; simp

lemma stabSwapRot_snocPad_padVec {n k N N' : ℕ} (hN : n + k ≤ N) (hNN' : N + 1 ≤ N')
    (v : EuclideanSpace ℝ (Fin (n + k))) (u : ℝ) :
    soActVec (stabSwapRot hN hNN') (snocPad hNN' (padVec hN v) u) =
      padVec (by omega : n + (k + 1) ≤ N') (snocCLM (v, u)) := by
  ext a; change ((stabSwapRot hN hNN').1 *ᵥ snocPad hNN' (padVec hN v) u) a = _
  rw [stabSwapRot_mulVec hN hNN']
  have hsnoc_lt : ∀ {i : Fin N'} (hi : i.1 < N), snocPad hNN' (padVec hN v) u i = padVec hN v ⟨i.1, hi⟩ := by
    intro i hi; simp [snocPad, padEuclid_apply, show i.1 < N + 1 by omega, Fin.snoc, hi]
  have hsnoc_N : snocPad hNN' (padVec hN v) u ⟨N, by omega⟩ = u := by
    simp [snocPad, padEuclid_apply, Fin.snoc]
  have hsnoc_gt : ∀ {i : Fin N'} (hi : N + 1 ≤ i.1), snocPad hNN' (padVec hN v) u i = 0 := by
    intro i hi; simp [snocPad, padEuclid_apply, show ¬ i.1 < N + 1 by omega]
  by_cases hlt : n + k < N
  · rw [dif_pos hlt]
    by_cases ha1 : a.1 = n + k
    · rw [if_pos ha1, hsnoc_N, padVec_apply_lt (by omega : n + (k + 1) ≤ N') _ (by omega)]
      simp [snocCLM, Fin.snoc, ha1]
    · by_cases ha2 : a.1 = N
      · rw [if_neg ha1, if_pos ha2, hsnoc_lt hlt, padVec_apply_ge hN v le_rfl, neg_zero,
          padVec_apply_ge (by omega : n + (k + 1) ≤ N') _ (by omega)]
      · rw [if_neg ha1, if_neg ha2]
        by_cases ha3 : a.1 < n + k
        · rw [hsnoc_lt (by omega), padVec_apply_lt hN v ha3,
            padVec_apply_lt (by omega : n + (k + 1) ≤ N') _ (by omega)]
          simp [snocCLM, Fin.snoc, ha3]
        · rw [padVec_apply_ge (by omega : n + (k + 1) ≤ N') _ (by omega)]
          by_cases haN : a.1 < N
          · rw [hsnoc_lt haN, padVec_apply_ge hN v (show n + k ≤ (⟨a.1, haN⟩ : Fin N).1 by dsimp; omega)]
          · exact hsnoc_gt (by omega)
  · rw [dif_neg hlt]
    have hEq : n + k = N := by omega
    by_cases ha3 : a.1 < n + k
    · rw [hsnoc_lt (by omega), padVec_apply_lt hN v ha3,
        padVec_apply_lt (by omega : n + (k + 1) ≤ N') _ (by omega)]
      simp [snocCLM, Fin.snoc, ha3]
    · by_cases ha1 : a.1 = n + k
      · have haN : a = ⟨N, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [haN, hsnoc_N, padVec_apply_lt (by omega : n + (k + 1) ≤ N') _ (by dsimp; omega)]
        simp [snocCLM, Fin.snoc, hEq]
      · rw [hsnoc_gt (by omega), padVec_apply_ge (by omega : n + (k + 1) ≤ N') _ (by omega)]

lemma mfderiv_padVec_succ_comp {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (x : M) (t : TangentSpace (𝓡 n) x) :
    (mfderiv (𝓡 n) (𝓡 (n + (k + 1))) ((padVec (Nat.le_succ (n + k))) ∘ e) x t :
        EuclideanSpace ℝ (Fin (n + (k + 1)))) =
      padVec (Nat.le_succ (n + k)) (mfderiv (𝓡 n) (𝓡 (n + k)) e x t) := by
  have h1 := mfderiv_comp x
    (padVec (Nat.le_succ (n + k))).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    ((he x).mdifferentiableAt (by simp))
  have h2 := congrArg (fun L => L t) h1
  rw [ContinuousLinearMap.comp_apply, (padVec (Nat.le_succ (n + k))).hasFDerivAt.hasMFDerivAt.mfderiv] at h2
  exact h2

lemma normalSubspace_padVec_succ_iff {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (x : M) (w : EuclideanSpace ℝ (Fin (n + (k + 1)))) :
    w ∈ normalSubspace n ((padVec (Nat.le_succ (n + k))) ∘ e) x ↔
      splitInit w ∈ normalSubspace n e x := by
  have hproj : projVec (Nat.le_succ (n + k)) w = splitInit w := PiLp.ext fun _ => rfl
  constructor
  · intro hw u hu
    rcases hu with ⟨t, rfl⟩
    let v : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e x t
    have h0 : ⟪padVec (Nat.le_succ (n + k)) v, w⟫ = 0 :=
      hw (padVec (Nat.le_succ (n + k)) v) ⟨t, mfderiv_padVec_succ_comp he x t⟩
    rw [inner_padVec_left, hproj] at h0; exact h0
  · intro hw u hu
    rcases hu with ⟨t, rfl⟩
    let v : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e x t
    let u' : EuclideanSpace ℝ (Fin (n + (k + 1))) :=
      mfderiv (𝓡 n) (𝓡 (n + (k + 1))) ((padVec (Nat.le_succ (n + k))) ∘ e) x t
    change ⟪u', w⟫ = 0
    rw [show u' = padVec (Nat.le_succ (n + k)) v from mfderiv_padVec_succ_comp he x t,
      inner_padVec_left, hproj]
    exact hw v ⟨t, rfl⟩

lemma stabSwapRot_smul_normalGaussMap {n k N N' : ℕ} (hN : n + k ≤ N) (hNN' : N + 1 ≤ N')
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (he'_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + (k + 1))) ((padVec (Nat.le_succ (n + k))) ∘ e) x))
    (x : M) :
    stabSwapRot hN hNN' • padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN x)) =
      normalGaussMap n ((padVec (Nat.le_succ (n + k))) ∘ e) he'_imm (by omega : n + (k + 1) ≤ N') x := by
  let A := stabSwapRot hN hNN'
  let P := padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN x))
  let Q := normalGaussMap n ((padVec (Nat.le_succ (n + k))) ∘ e) he'_imm (by omega : n + (k + 1) ≤ N') x
  have hP_proj : ∀ v : EuclideanSpace ℝ (Fin (n + k)), v ∈ normalSubspace n e x →
      ∀ u : ℝ, (A • P).1 *ᵥ padVec (by omega : n + (k + 1) ≤ N') (snocCLM (v, u)) =
        padVec (by omega : n + (k + 1) ≤ N') (snocCLM (v, u)) := fun v hv u => by
    rw [← stabSwapRot_snocPad_padVec hN hNN' v u]
    have hPv : P.1 *ᵥ snocPad hNN' (padVec hN v) u = snocPad hNN' (padVec hN v) u :=
      padStabGr_mulVec_snocPad hNN' (normalGaussMap n e he_imm hN x) (padVec hN v) u
        (normalGaussMap_mulVec_padVec he_imm hN hv)
    exact soActVec_mem_taut (θ := unorientedStructure (k + 1) N') A P _ hPv
  have hAP_Q : (A • P).1 * Q.1 = Q.1 := by
    ext i j
    have hcol_eq : ∀ z : EuclideanSpace ℝ (Fin N'),
        ((A • P).1 * Q.1) *ᵥ z = Q.1 *ᵥ z := fun z => by
      rw [← Matrix.mulVec_mulVec]
      let nz := normalProj n ((padVec (Nat.le_succ (n + k))) ∘ e) x (projVec (by omega) z)
      have hQz : Q.1 *ᵥ z = (padVec (by omega : n + (k + 1) ≤ N') nz : Fin N' → ℝ) :=
        normalProjMatrix_mulVec n _ _ x z
      have hnz_mem : nz ∈ normalSubspace n ((padVec (Nat.le_succ (n + k))) ∘ e) x :=
        Submodule.starProjection_apply_mem _ _
      have hnz_snoc : nz = snocCLM (splitInit nz, splitLast nz) :=
        PiLp.ext fun r => Fin.lastCases (by simp [snocCLM, splitLast]) (fun r' => by simp [snocCLM, splitInit]) r
      rw [hQz, hnz_snoc]
      exact hP_proj (splitInit nz) ((normalSubspace_padVec_succ_iff he x nz).mp hnz_mem) (splitLast nz)
    have := congrFun (hcol_eq (EuclideanSpace.single j (1 : ℝ))) i
    simpa [Matrix.mulVec, dotProduct] using this
  let D : Matrix (Fin N') (Fin N') ℝ := (A • P).1 - Q.1
  have hD_symm : Dᵀ = D := by dsimp only [D]; rw [Matrix.transpose_sub, (A • P).2.1, Q.2.1]
  have hD_sq : Dᵀ * D = D := by
    have hQ_AP : Q.1 * (A • P).1 = Q.1 := by
      have := congrArg Matrix.transpose hAP_Q; rwa [Matrix.transpose_mul, (A • P).2.1, Q.2.1] at this
    rw [hD_symm]; dsimp only [D]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, (A • P).2.2.1, Q.2.2.1, hAP_Q, hQ_AP]; abel
  have hD_tr : (Dᵀ * D).trace = 0 := by
    rw [hD_sq]; dsimp only [D]; rw [Matrix.trace_sub, (A • P).2.2.2, Q.2.2.2, sub_self]
  have hsum : ∑ i : Fin N', ∑ j : Fin N', (D j i) ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq] using hD_tr
  have hD0 : D = 0 := by
    ext j i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (Finset.mem_univ j))
  exact Subtype.ext (sub_eq_zero.mp hD0)

end SwapRotation

end SymmetryPhysics.Topology.GeometricBordism.Theta
