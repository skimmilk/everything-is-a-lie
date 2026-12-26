/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.HalfSmashIntHomology
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SerreFiniteGenPi
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingPiEquiv

/-!
# Levelwise Finite-Type Homotopy Groups of `MSpin` and `(ℍℙ^n)_+ ∧ MSpin`

Combines `HalfSmashIntHomology`, `SerreFiniteGenPi`, and `SingPiEquiv` to prove that every level
`k ≥ 2` of `mspinSpectrum` and `hpSmashMSpinSpectrum n` is simply connected with finitely generated
homotopy groups:

1. **Simple connectivity (`thomSpace_pathConnected`, `halfSmash_pathConnected`,
   `kanPi_zero_subsingleton_of_pathConnected`, `hpSmashMSpin_pi1_subsingleton`,
   `mspin_pi1_subsingleton`):** for `k ≥ 2`, both `MSpin_k` and `(ℍℙ^n)_+ ∧ MSpin_k` are
   path-connected and have trivial fundamental group.
2. **Serre finite generation of level homotopy groups (`pointedHomotopyGroup_finite_of_fg_intHomology`,
   `hpSmashMSpin_level_pi_finite_succ`, `hpSmashMSpin_level_pi_finite`,
   `hpSmashMSpin_spectrumLevelGroup_finite`, `mspin_level_pi_finite_succ`,
   `mspin_level_pi_finite`, `mspin_spectrumLevelGroup_finite`):** every
   `π_{k+d}((ℍℙ^n)_+ ∧ MSpin_k)` and `π_{k+d}(MSpin_k)` (`k ≥ 2`) is finitely generated as a
   `ℤ`-module.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.BSpinManifoldAndThom
open SymmetryPhysics.Topology.GeometricBordism.HalfSmashIntHomology
open SymmetryPhysics.Topology.GeometricBordism.QuatProj
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SingKan
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
open SymmetryPhysics.Topology.GeometricBordism.SerreFiniteGenPi

namespace SymmetryPhysics.Topology.GeometricBordism.MSpinFiniteType

/-! ### 1. Simple Connectivity of `MSpin_k` and `(ℍℙ^n)_+ ∧ MSpin_k` (`k ≥ 2`) -/

section SimpleConnectivity

/-- Every Thom space of a rank-`k` (`1 ≤ k`) Euclidean bundle is path-connected to its basepoint. -/
theorem thomSpace_pathConnected {B : Type} [TopologicalSpace B] {k : ℕ} (hk : 1 ≤ k)
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin k)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) E]
    (y : ThomSpace (EuclideanSpace ℝ (Fin k)) E) :
    Nonempty (Path y (thomBasepoint (EuclideanSpace ℝ (Fin k)) E)) := by
  refine Quotient.inductionOn y fun a => ?_
  cases a with
  | inr _ => exact ⟨Path.refl _⟩
  | inl p =>
    by_cases hv : p.1.2 = 0
    · let tr := trivializationAt (EuclideanSpace ℝ (Fin k)) E p.1.1
      have hmem : p.1.1 ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ _
      let e0 : EuclideanSpace ℝ (Fin k) :=
        (EuclideanSpace.equiv (Fin k) ℝ).symm (Pi.single (M := fun _ : Fin k => ℝ) (⟨0, hk⟩ : Fin k) (1 : ℝ))
      have he0 : e0 ≠ 0 := fun h => by
        have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin k) => u ⟨0, hk⟩) h
        change (Pi.single (M := fun _ : Fin k => ℝ) (⟨0, hk⟩ : Fin k) (1 : ℝ)) ⟨0, hk⟩ = 0 at h0; simp at h0
      let w : E p.1.1 := (tr.linearEquivAt ℝ p.1.1 hmem).symm e0
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun h =>
        he0 ((tr.linearEquivAt ℝ p.1.1 hmem).symm.injective (h.trans (map_zero _).symm))
      let u : E p.1.1 := (‖w‖⁻¹) • w
      have hu : ‖u‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
      refine ⟨⟨⟨fun t => thomMk ⟨Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) p.1.1 ((t : ℝ) • u),
          by change ‖(t : ℝ) • u‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, hu, mul_one]; exact t.2.2⟩,
        continuous_thomMk.comp (Continuous.subtype_mk (continuous_bundle_smul E continuous_subtype_val
          (continuous_const (y := Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) p.1.1 u)))
          fun t => by change ‖(t : ℝ) • u‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, hu, mul_one]; exact t.2.2)⟩,
        by change thomMk _ = thomMk p; congr 1; exact Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [hv]))),
        thomMk_eq_basepoint_of_norm_eq_one _ (by change ‖(1 : ℝ) • u‖ = 1; rw [one_smul, hu])⟩⟩
    · have hvn : 0 < ‖p.1.2‖ := norm_pos_iff.mpr hv
      have hpos : ∀ t : unitInterval, 0 < (1 - (t : ℝ)) + (t : ℝ) * ‖p.1.2‖⁻¹ := fun t => by
        by_cases ht : (t : ℝ) = 0; · rw [ht]; norm_num
        · nlinarith [lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2, inv_pos.mpr hvn]
      have hle : ∀ t : unitInterval, ‖((1 - (t : ℝ)) + (t : ℝ) * ‖p.1.2‖⁻¹) • p.1.2‖ ≤ 1 := fun t => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos t), add_mul, mul_assoc, inv_mul_cancel₀ hvn.ne', mul_one]
        nlinarith [t.2.1, t.2.2, p.2]
      refine ⟨⟨⟨fun t => thomMk ⟨Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) p.1.1
          (((1 - (t : ℝ)) + (t : ℝ) * ‖p.1.2‖⁻¹) • p.1.2), hle t⟩,
        continuous_thomMk.comp (Continuous.subtype_mk (continuous_bundle_smul E
          (((continuous_const (y := (1 : ℝ))).sub continuous_subtype_val).add
            (continuous_subtype_val.mul (continuous_const (y := ‖p.1.2‖⁻¹))))
          (continuous_const (y := p.1))) fun t => hle t)⟩,
        by change thomMk _ = thomMk p; congr 1; exact Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))),
        thomMk_eq_basepoint_of_norm_eq_one _ (by
          change ‖((1 - (1 : ℝ)) + (1 : ℝ) * ‖p.1.2‖⁻¹) • p.1.2‖ = 1
          rw [sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne'])⟩⟩

/-- If `Y` is path-connected to `y₀`, then `HalfSmash X Y y₀` is path-connected to its basepoint. -/
theorem halfSmash_pathConnected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {y₀ : Y}
    (hY : ∀ y : Y, Nonempty (Path y y₀)) (q : HalfSmash X Y y₀) :
    Nonempty (Path q (halfSmashBasepoint X Y y₀)) := by
  refine Quotient.inductionOn q fun a => ?_
  cases a with
  | inr _ => exact ⟨Path.refl _⟩
  | inl xy =>
    obtain ⟨γ⟩ := hY xy.2
    exact ⟨⟨⟨fun t => halfSmashMk xy.1 (γ t), continuous_halfSmashMk.comp (continuous_const.prodMk γ.continuous)⟩,
      by change halfSmashMk xy.1 (γ 0) = halfSmashMk xy.1 xy.2; rw [γ.source],
      by change halfSmashMk xy.1 (γ 1) = halfSmashBasepoint X Y y₀; rw [γ.target, halfSmashMk_base]⟩⟩

/-- Path-connectedness to `z₀` implies `Subsingleton (kanPi (Sing Z) z₀ 0)`. -/
theorem kanPi_zero_subsingleton_of_pathConnected {Z : Type} [TopologicalSpace Z] (z₀ : Z)
    (hZ : ∀ z : Z, Nonempty (Path z z₀)) :
    Subsingleton (kanPi (TopCat.toSSet.obj (TopCat.of Z)) (TopCat.toSSetObj₀Equiv.symm z₀) 0) := by
  refine (kanPiZeroEquiv (TopCat.toSSet.obj (TopCat.of Z)) (TopCat.toSSetObj₀Equiv.symm z₀)).subsingleton_congr.mpr ?_
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ c : SSet.π₀ (TopCat.toSSet.obj (TopCat.of Z)),
      c = SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm z₀) from (h a).trans (h b).symm
  intro c; induction c with | mk x =>
  let z : Z := ((TopCat.of Z).toSSetObjEquiv (op ⦋0⦌) x) (stdSimplex.vertex 0)
  obtain ⟨γ⟩ := hZ z
  let e : (TopCat.toSSet.obj (TopCat.of Z)) _⦋1⦌ :=
    ((TopCat.of Z).toSSetObjEquiv (op ⦋1⦌)).symm
      ⟨fun t => γ ⟨t.1 1, t.2.1 1, by have h := t.2.2; rw [Fin.sum_univ_two] at h; linarith [t.2.1 0]⟩,
       γ.continuous.comp (Continuous.subtype_mk ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val) _)⟩
  have h1 : (TopCat.toSSet.obj (TopCat.of Z)).δ (1 : Fin 2) e = x := by
    apply ((TopCat.of Z).toSSetObjEquiv (op ⦋0⦌)).injective
    ext u
    rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
    have hs : (stdSimplex.map (1 : Fin 2).succAbove u).1 1 = 0 := stdSimplex_map_succAbove_self (1 : Fin 2) u
    have hu : u = stdSimplex.vertex 0 := Subtype.ext (funext fun i => by fin_cases i; simpa [Fin.sum_univ_one] using u.2.2)
    have hval : ((TopCat.of Z).toSSetObjEquiv (op ⦋0⦌) x) u = z := by rw [hu]
    exact (congrArg γ (Subtype.ext hs)).trans (γ.source.trans hval.symm)
  have h0 : (TopCat.toSSet.obj (TopCat.of Z)).δ (0 : Fin 2) e = TopCat.toSSetObj₀Equiv.symm z₀ := by
    apply ((TopCat.of Z).toSSetObjEquiv (op ⦋0⦌)).injective
    ext u
    rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
    have hs : (stdSimplex.map (0 : Fin 2).succAbove u).1 1 = 1 := by
      have hsum := (stdSimplex.map (0 : Fin 2).succAbove u).2.2
      rw [Fin.sum_univ_two, show (stdSimplex.map (0 : Fin 2).succAbove u).1 0 = 0 from
        stdSimplex_map_succAbove_self (0 : Fin 2) u] at hsum; linarith
    have hu : u = stdSimplex.vertex 0 := Subtype.ext (funext fun i => by fin_cases i; simpa [Fin.sum_univ_one] using u.2.2)
    have hval : ((TopCat.of Z).toSSetObjEquiv (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm z₀)) u = z₀ := by
      rw [hu]; exact (TopCat.toSSetObj₀Equiv (X := TopCat.of Z)).apply_symm_apply z₀
    exact (congrArg γ (Subtype.ext hs)).trans (γ.target.trans hval.symm)
  exact SSet.π₀.sound (SSet.Edge.mk e h1 h0)

/-- For `k ≥ 2`, `π_1((ℍℙ^n)_+ ∧ MSpin_k) = 0`. -/
theorem hpSmashMSpin_pi1_subsingleton (n k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (PointedHomotopyGroup 1 ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k)) := by
  have : SOEquivariantStructure (mspinSpectrumData.theta k) :=
    inferInstanceAs (SOEquivariantStructure (spinStructure _ _ _))
  exact halfSmash_pointedHomotopyGroup_subsingleton_of_lt (m := 1)
    (mspinSpectrumData.theta k) (QuatProjManifold n) (by omega) (by omega)

/-- For `k ≥ 2`, `π_1(MSpin_k) = 0`. -/
theorem mspin_pi1_subsingleton (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (PointedHomotopyGroup 1 (mspinSpectrum.space k) (mspinSpectrum.base k)) := by
  have : SOEquivariantStructure (mspinSpectrumData.theta k) :=
    inferInstanceAs (SOEquivariantStructure (spinStructure _ _ _))
  have : Subsingleton (PointedHomotopyGroup 1
      (HalfSmash PUnit.{1} (mspinSpectrum.space k) (mspinSpectrum.base k))
      (halfSmashBasepoint PUnit.{1} (mspinSpectrum.space k) (mspinSpectrum.base k))) :=
    halfSmash_pointedHomotopyGroup_subsingleton_of_lt (m := 1)
      (mspinSpectrumData.theta k) PUnit.{1} (by omega) (by omega)
  let e := halfSmashPUnitHomeomorph (mspinSpectrum.space k) (mspinSpectrum.base k)
  let f : C(HalfSmash PUnit.{1} (mspinSpectrum.space k) (mspinSpectrum.base k), mspinSpectrum.space k) := ⟨e, e.continuous⟩
  let g : C(mspinSpectrum.space k, HalfSmash PUnit.{1} (mspinSpectrum.space k) (mspinSpectrum.base k)) := ⟨e.symm, e.symm.continuous⟩
  have hf : f (halfSmashBasepoint PUnit.{1} _ _) = mspinSpectrum.base k := halfSmashPUnitHomeomorph_basepoint _ _
  have hg : g (mspinSpectrum.base k) = halfSmashBasepoint PUnit.{1} _ _ := e.injective ((e.apply_symm_apply _).trans hf.symm)
  have hfg : (f.comp g) (mspinSpectrum.base k) = mspinSpectrum.base k := by change f (g _) = _; rw [hg, hf]
  have hsurj : Function.Surjective (inducedAddHom 1 f hf) := fun y =>
    ⟨inducedAddHom 1 g hg y, by
      have hcomp := DFunLike.congr_fun (inducedAddHom_comp 1 f hf g hg) y
      rw [← AddMonoidHom.comp_apply, ← hcomp]
      have hid : f.comp g = ContinuousMap.id _ := ContinuousMap.ext e.apply_symm_apply
      have hEq : inducedAddHom 1 (f.comp g) hfg = inducedAddHom 1 (ContinuousMap.id _) rfl := by cases hid; rfl
      rw [hEq, inducedAddHom_id]; rfl⟩
  exact hsurj.subsingleton

end SimpleConnectivity

/-! ### 2. Finite Generation of Level Homotopy Groups and Concrete Sanity Check -/

section LevelFiniteType

/-- **Topological Serre finite-generation theorem:** if `(Z, z₀)` is simply connected with finitely
generated integral singular homology in degrees `≤ d`, then `PointedHomotopyGroup (q + 2) Z z₀` is
finitely generated as a `ℤ`-module for all `q + 2 ≤ d`. -/
theorem pointedHomotopyGroup_finite_of_fg_intHomology {Z : Type} [TopologicalSpace Z] (z₀ : Z)
    (hZ0 : ∀ z : Z, Nonempty (Path z z₀))
    (hZ1 : Subsingleton (PointedHomotopyGroup 1 Z z₀)) (d : ℕ)
    (hH : ∀ q ≤ d, Module.Finite ℤ (IntTopHomology Z q)) :
    ∀ q, q + 2 ≤ d → Module.Finite ℤ (PointedHomotopyGroup (q + 2) Z z₀) := by
  let S : SSet.{0} := TopCat.toSSet.obj (TopCat.of Z)
  let x₀ : S _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm z₀
  have hK0 : Subsingleton (kanPi S x₀ 0) := kanPi_zero_subsingleton_of_pathConnected z₀ hZ0
  have hK1 : Subsingleton (kanPi S x₀ 1) := by
    have hadd : Subsingleton (Additive (kanPi S x₀ 1)) :=
      (singPiAddEquiv 0 Z z₀).toEquiv.subsingleton_congr.mpr hZ1
    exact ⟨fun a b => Additive.ofMul.injective (@Subsingleton.elim _ hadd (Additive.ofMul a) (Additive.ofMul b))⟩
  have hPi := serre_fg_kanPi_of_fg_intHomology (X := S) x₀ hK0 hK1 d hH
  intro q hq
  have := hPi q hq
  exact Module.Finite.equiv (singPiAddEquiv (q + 1) Z z₀).toIntLinearEquiv

private lemma pointedHomotopyGroup_finite_of_succ {m : ℕ} (hm : 2 ≤ m) {Z : Type} [TopologicalSpace Z]
    {z₀ : Z} (h : ∀ q, q + 2 = m → Module.Finite ℤ (PointedHomotopyGroup (q + 2) Z z₀)) :
    @Module.Finite ℤ (PointedHomotopyGroup m Z z₀) _
      (@AddCommGroup.toAddCommMonoid _ (pointedHomotopyGroupAddCommGroup hm Z z₀))
      (@AddCommGroup.toIntModule _ (pointedHomotopyGroupAddCommGroup hm Z z₀)) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
  have hq := h q rfl
  let A : AddCommGroup (PointedHomotopyGroup (q + 2) Z z₀) := pointedHomotopyGroupAddCommGroup hm Z z₀
  let f : @AddMonoidHom (PointedHomotopyGroup (q + 2) Z z₀) (PointedHomotopyGroup (q + 2) Z z₀)
      inferInstance A.toAddZeroClass.toAddZero := ⟨⟨id, rfl⟩, fun _ _ => rfl⟩
  let fLin : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
      (PointedHomotopyGroup (q + 2) Z z₀) (PointedHomotopyGroup (q + 2) Z z₀)
      inferInstance A.toAddCommMonoid inferInstance A.toIntModule :=
    @AddMonoidHom.toIntLinearMap _ _ inferInstance A f
  exact Module.Finite.of_surjective fLin fun x => ⟨x, rfl⟩

private lemma hpSmashMSpin_pathConnected (n k : ℕ) (hk : 1 ≤ k) (q : (hpSmashMSpinSpectrum n).space k) :
    Nonempty (Path q ((hpSmashMSpinSpectrum n).base k)) :=
  halfSmash_pathConnected
    (thomSpace_pathConnected hk (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle) q

/-- For every `n : ℕ`, `k ≥ 2`, and `q : ℕ`, `π_{q+2}((ℍℙ^n)_+ ∧ MSpin_k)` is finitely generated. -/
theorem hpSmashMSpin_level_pi_finite_succ (n k q : ℕ) (hk : 2 ≤ k) :
    Module.Finite ℤ (PointedHomotopyGroup (q + 2)
      ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k)) :=
  pointedHomotopyGroup_finite_of_fg_intHomology ((hpSmashMSpinSpectrum n).base k)
    (hpSmashMSpin_pathConnected n k (by omega))
    (hpSmashMSpin_pi1_subsingleton n k hk) (q + 2)
    (fun r _ => hpSmashMSpin_intHomology_finite n k r (by omega)) q le_rfl

/-- For every `n : ℕ`, `k ≥ 2`, and `d : ℕ`, `π_{k+d}((ℍℙ^n)_+ ∧ MSpin_k)` is finitely generated
as a `ℤ`-module. -/
theorem hpSmashMSpin_level_pi_finite (n k d : ℕ) (hk : 2 ≤ k) :
    letI : AddCommGroup (PointedHomotopyGroup (k + d)
      ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k)) :=
      pointedHomotopyGroupAddCommGroup (by omega) _ _
    Module.Finite ℤ (PointedHomotopyGroup (k + d)
      ((hpSmashMSpinSpectrum n).space k) ((hpSmashMSpinSpectrum n).base k)) :=
  pointedHomotopyGroup_finite_of_succ (by omega) fun q _ => hpSmashMSpin_level_pi_finite_succ n k q hk

/-- Every level group `spectrumLevelGroup (hpSmashMSpinSpectrum n) d r` with `2 ≤ stableShift d + r`
is finitely generated as a `ℤ`-module. -/
theorem hpSmashMSpin_spectrumLevelGroup_finite (n : ℕ) (d : ℤ) (r : ℕ) (hr : 2 ≤ stableShift d + r) :
    Module.Finite ℤ (spectrumLevelGroup (hpSmashMSpinSpectrum n) d r) :=
  pointedHomotopyGroup_finite_of_succ (by have := two_le_stableDeg d; omega)
    fun q _ => hpSmashMSpin_level_pi_finite_succ n (stableShift d + r) q hr

/-- For every `k ≥ 2` and `q : ℕ`, `π_{q+2}(MSpin_k)` is finitely generated. -/
theorem mspin_level_pi_finite_succ (k q : ℕ) (hk : 2 ≤ k) :
    Module.Finite ℤ (PointedHomotopyGroup (q + 2) (mspinSpectrum.space k) (mspinSpectrum.base k)) :=
  pointedHomotopyGroup_finite_of_fg_intHomology (mspinSpectrum.base k)
    (thomSpace_pathConnected (by omega) (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle)
    (mspin_pi1_subsingleton k hk) (q + 2)
    (fun r _ => mspin_intHomology_finite (by omega) r) q le_rfl

/-- For every `k ≥ 2` and `d : ℕ`, `π_{k+d}(MSpin_k)` is finitely generated as a `ℤ`-module. -/
theorem mspin_level_pi_finite (k d : ℕ) (hk : 2 ≤ k) :
    letI : AddCommGroup (PointedHomotopyGroup (k + d)
      (mspinSpectrum.space k) (mspinSpectrum.base k)) :=
      pointedHomotopyGroupAddCommGroup (by omega) _ _
    Module.Finite ℤ (PointedHomotopyGroup (k + d)
      (mspinSpectrum.space k) (mspinSpectrum.base k)) :=
  pointedHomotopyGroup_finite_of_succ (by omega) fun q _ => mspin_level_pi_finite_succ k q hk

/-- Every level group `spectrumLevelGroup mspinSpectrum d r` with `2 ≤ stableShift d + r` is
finitely generated as a `ℤ`-module. -/
theorem mspin_spectrumLevelGroup_finite (d : ℤ) (r : ℕ) (hr : 2 ≤ stableShift d + r) :
    Module.Finite ℤ (spectrumLevelGroup mspinSpectrum d r) :=
  pointedHomotopyGroup_finite_of_succ (by have := two_le_stableDeg d; omega)
    fun q _ => mspin_level_pi_finite_succ (stableShift d + r) q hr

/-- Concrete non-vacuous sanity check: `π_3((ℍℙ^1)_+ ∧ MSpin_3)` and `π_3(MSpin_3)` are finitely
generated `ℤ`-modules, and `H_0((ℍℙ^1)_+ ∧ MSpin_3; ℤ)` is nontrivial (`≃ ℤ`). -/
theorem mspinFiniteType_sanity :
    Module.Finite ℤ (PointedHomotopyGroup 3 ((hpSmashMSpinSpectrum 1).space 3) ((hpSmashMSpinSpectrum 1).base 3)) ∧
    Module.Finite ℤ (PointedHomotopyGroup 3 (mspinSpectrum.space 3) (mspinSpectrum.base 3)) ∧
    Nontrivial (IntTopHomology ((hpSmashMSpinSpectrum 1).space 3) 0) := by
  let S : SSet.{0} := TopCat.toSSet.obj (TopCat.of ((hpSmashMSpinSpectrum 1).space 3))
  let x₀ : S _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm ((hpSmashMSpinSpectrum 1).base 3)
  have hK0 : Subsingleton (kanPi S x₀ 0) :=
    kanPi_zero_subsingleton_of_pathConnected ((hpSmashMSpinSpectrum 1).base 3)
      (hpSmashMSpin_pathConnected 1 3 (by omega))
  exact ⟨hpSmashMSpin_level_pi_finite_succ 1 3 1 (by omega),
    mspin_level_pi_finite_succ 3 1 (by omega),
    (intHomology_zero_equiv_int_of_connected (F := S) x₀ hK0).toEquiv.nontrivial⟩

end LevelFiniteType

end SymmetryPhysics.Topology.GeometricBordism.MSpinFiniteType
