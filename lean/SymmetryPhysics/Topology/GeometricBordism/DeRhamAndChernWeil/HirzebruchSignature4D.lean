/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilHirzebruch4D
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalWhiteheadAndOmega4SO

/-!
# Hirzebruch's 4D Signature Theorem

Unconditional proof of Hirzebruch's signature theorem for every compact Hausdorff smooth closed
oriented 4-manifold `(M, O)`, obtained by combining:
- oriented bordism invariance of the signature `σ(M)` (`SignatureBordismInvariance`),
  the topological first Pontryagin number `⟨p₁(TM), [M]_ℤ⟩` (`FirstPontryaginBordism`),
  and the Chern–Weil curvature integral `∫_M p₁(R_∇)` (`ChernWeilBordismInvariance`);
- the `ℂℙ²` evaluations `σ(ℂℙ²) = 1`, `⟨p₁(Tℂℙ²), [ℂℙ²]_ℤ⟩ = 3`, and `∫_{ℂℙ²} p₁(R_∇) = 3`
  (`CP2SignatureSign`, `CP2PontryaginAndBordism`, `ChernWeilCP2Euler`); and
- rational generation of `Ω₄^{SO}(pt)` by `[ℂℙ²]` (`RationalWhiteheadAndOmega4SO`).

## Main Theorems

1. `hirzebruch_signature_4d_topological`: `3 * σ(M, O_int) = ⟨p₁(TM), [M]_ℤ⟩`.
2. `hirzebruch_signature_4d_chernWeil`:
   `(σ(M, O_int) : ℝ) = (1 / 3) * ∫_M p₁(R_∇)` for every smooth orthogonal connection `∇`.
3. `deRhamIntegrationHom_firstPontryaginClass_eq_topological`:
   `deRhamIntegrationHom([firstPontryaginCurvatureForm ∇]) = 1 ⊗ p₁(TM)` in `H⁴(M; ℝ)`
   for every smooth orthogonal connection `∇`.
-/

noncomputable section

open Manifold
open scoped Classical ContDiff TensorProduct
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.RationalOmega4SO

namespace SymmetryPhysics.Topology.GeometricBordism

/-- **Hirzebruch's 4D Signature Theorem (topological form):**
For every compact Hausdorff smooth closed 4-manifold `M` with oriented atlas `O`,
`3 * σ(M, O_int) = ⟨p₁(TM), [M]_ℤ⟩`. -/
theorem hirzebruch_signature_4d_topological
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (O : OrientedAtlas (𝓡 4) M) :
    3 * manifoldSignature 1 M (orientedAtlasToIntManifoldOrientation O) =
      intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M)) 1)
        (intManifoldFundamentalClass 4 M (orientedAtlasToIntManifoldOrientation O)) :=
  (hirzebruch_signature_4d_of_rational_cp2_gen 7 13 (by omega) (by omega)
    omega4_SO_7_13_rational_generated_by_cp2.1 M O).1

/-- **Hirzebruch's 4D Signature Theorem (Chern–Weil curvature-integral form):**
For every compact Hausdorff smooth closed 4-manifold `M` with oriented atlas `O` and every
smooth orthogonal connection `∇ : SmoothOrthogonalConnection 4 M` on `TM`,
`(σ(M, O_int) : ℝ) = (1 / 3) * ∫_M p₁(R_∇)`. -/
theorem hirzebruch_signature_4d_chernWeil
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (O : OrientedAtlas (𝓡 4) M)
    (conn : SmoothOrthogonalConnection 4 M) :
    (manifoldSignature 1 M (orientedAtlasToIntManifoldOrientation O) : ℝ) =
      (1 / 3 : ℝ) * integralForm (𝓡 4) (stdBasis 4) O (firstPontryaginCurvatureForm conn) :=
  (hirzebruch_signature_4d_of_rational_cp2_gen 7 13 (by omega) (by omega)
    omega4_SO_7_13_rational_generated_by_cp2.1 M O).2.1 conn

/-- **Universal Chern–Weil vs. Topological First Pontryagin Class in `H⁴(M; ℝ)`:**
For every compact Hausdorff smooth closed oriented 4-manifold `(M, O)` and every smooth orthogonal
connection `conn : SmoothOrthogonalConnection 4 M`, the de Rham class of the Chern–Weil 4-form
`firstPontryaginCurvatureForm conn` coincides with `1 ⊗ p₁(TM)` in real singular cohomology
`H⁴(M; ℝ)`. -/
theorem deRhamIntegrationHom_firstPontryaginClass_eq_topological
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (O : OrientedAtlas (𝓡 4) M)
    (conn : SmoothOrthogonalConnection 4 M) :
    deRhamIntegrationHom 4 M 4 (firstPontryaginClass conn.toBundleConnection) =
      intTensorRealToRealSingular M 4
        ((1 : ℝ) ⊗ₜ[ℤ] pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M)) 1) :=
  (hirzebruch_signature_4d_of_rational_cp2_gen 7 13 (by omega) (by omega)
    omega4_SO_7_13_rational_generated_by_cp2.1 M O).2.2 conn

/-- Concrete non-vacuous witness instantiating all three unconditional 4D Hirzebruch theorems on
`ℂℙ²` with its canonical complex orientation `cpOrientedAtlas2`. -/
theorem hirzebruch_signature_4d_cp2_witness :
    (manifoldSignature 1 (ComplexProjManifold 2) (complexProjIntOrientation 2) = 1) ∧
    (intTopKronecker 4
        (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1)
        (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) = 3) ∧
    (∀ conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2),
      integralForm (𝓡 4) (stdBasis 4) cpOrientedAtlas2 (firstPontryaginCurvatureForm conn) = 3) := by
  have hO2 : orientedAtlasToIntManifoldOrientation cpOrientedAtlas2 = complexProjIntOrientation 2 := by
    have hgen : (orientedAtlasToIntManifoldOrientation cpOrientedAtlas2).localGen =
        (complexProjIntOrientation 2).localGen := by
      funext p
      obtain ⟨i, hi⟩ := cpAffineChart_exists_mem 2 p
      rw [orientedAtlasToIntManifoldOrientation_localGen_eq_chart cpOrientedAtlas2 i hi,
        complexProjIntOrientation_localGen 2 i hi]
      rfl
    cases ha : orientedAtlasToIntManifoldOrientation cpOrientedAtlas2
    cases hb : complexProjIntOrientation 2
    rw [ha, hb] at hgen
    simp only at hgen
    subst hgen
    rfl
  have htop := hirzebruch_signature_4d_topological (ComplexProjManifold 2) cpOrientedAtlas2
  have hcw := hirzebruch_signature_4d_chernWeil (ComplexProjManifold 2) cpOrientedAtlas2
  rw [hO2] at htop
  have hsig : manifoldSignature 1 (ComplexProjManifold 2) (complexProjIntOrientation 2) = 1 :=
    manifoldSignature_cp2_eq_one
  refine ⟨hsig, by linarith, fun conn ↦ ?_⟩
  have h := hcw conn
  rw [hO2, hsig] at h
  linarith

end SymmetryPhysics.Topology.GeometricBordism
