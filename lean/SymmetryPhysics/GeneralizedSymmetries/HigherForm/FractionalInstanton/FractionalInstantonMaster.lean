/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.PSUNCoweightChernWeil
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.BogomolovCurvature4D
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.THooftTorusBundle4D
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.MaximalTorusChernWeil4D
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.PSONChernWeil4D

/-!
# Master Theorem: First-Principles 4D Fractional-Instanton Derivation for `PSU(N)` and `SO(N)`/`PSO(N)`

This master module packages the complete first-principles Lie-algebraic and Chern–Weil derivation
of the 4D fractional-instanton formulas in `PSUNFractionalInstantons4D.lean`:

1. **`psun_fractional_instanton_first_principles_master`:**
   - Explicit fundamental center cocharacter `H_N = diag(1, …, 1, -(N - 1)) ∈ i 𝔰𝔲(N)` with
     `Tr(H_N) = 0`, `Tr(H_N²) = N(N - 1)`, and center-generating `SU(N)` loop `γ_N(t)` obeying
     `γ_N(1) = e^{2πi / N} I_N` and `γ_N(k) = I_N ↔ N ∣ k`.
   - Universal coweight mod-`ℤ` theorem for EVERY integer coweight `lam : Fin N → ℤ`.
   - Exact non-abelian `U(N)`-lift Bogomolov curvature-form identity
     `q_{PSU}(F₀) = c₂^{CW}(F) - ((N - 1) / (2N)) c₁^{CW}(F)²` (pointwise and integrated).
   - Explicit constant-curvature `'t Hooft` twisted `PSU(N)` connection on `T⁴` with `SU(N)`
     transition functions obeying the exact gauge-transformation law, `'t Hooft` twisted cocycle
     identity, and 4D Lebesgue Chern–Weil integral `Q(A) = psunFracInstanton N t4Form B`.
   - Characteristic-number / splitting-principle formula on a symmetric integer intersection
     lattice `(ℤʳ, Q)` for `N`-tuples of integer classes (sums of line bundles), with mod-`ℤ`
     universality, lift-independence, and minimal lift matching `thooftChernWeilIntegral` on `T⁴`.
2. **`pso_fractional_instanton_first_principles_master`:**
   - Exact `B_1` vs. `B_m`/`D_m` (`m ≥ 2`) basic-coroot Dynkin-index factor-of-2 jump.
   - Intersection-lattice characteristic-number formulas matching `so3FracInstanton`,
     `soOddFracInstanton`, `pso4kPlus2FracInstanton`, and `pso4kFracInstanton` modulo `ℤ`,
     including `PSO(4) = SO(3) × SO(3)`, `PSO(6) = PSU(4)`, `PSO(10)`, and `PSO(8)` orthogonal
     Cartan triality invariance.
3. **`fractional_instanton_concrete_witnesses`:**
   - Concrete non-vacuous evaluations on `T⁴`, `S² × S²`, and `ℂℙ²` for `SU(2)/ℤ₂`, `SU(3)/ℤ₃`,
     `SU(4)/ℤ₄`, `PSO(10)`, and `PSO(8)`.

Scope: Actual smooth connections, `'t Hooft` transition cocycles, and 4D Lebesgue curvature
integrals are proved for constant-curvature `PSU(N)` bundles on `T⁴` (`THooftTorusBundle4D.lean`),
alongside the exact pointwise and integrated Bogomolov curvature-form identity for arbitrary
(possibly non-abelian) `U(N)` curvature tensors (`BogomolovCurvature4D.lean`). For general
intersection lattices `(ℤʳ, Q)` and for `SO(N)`/`PSO(N)`, `MaximalTorusChernWeil4D.lean` and
`PSONChernWeil4D.lean` prove the characteristic-number formulas for sums of line bundles / Cartan
vectors on the integer intersection lattice rather than constructing smooth bundles or curvature
integrals on general 4-manifolds. General non-abelian `PSU(N)` bundle difference-integrality
remains outside this module.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Complex Real MeasureTheory SymmetryPhysics.Topology.VanDerBlij
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open scoped Matrix BigOperators Real

noncomputable section

/-- **First-Principles `PSU(N)` Fractional-Instanton Master Theorem:**
Derives `psunFracInstanton N Q B = -((N - 1) / (2N)) · 𝒫(B)` from first principles across
Lie-algebraic center cocharacters, arbitrary integer coweights, non-abelian `U(N)`-lift Bogomolov
curvature forms, explicit constant-curvature `'t Hooft` bundles with 4D Lebesgue integrals on `T⁴`,
and the characteristic-number formula for sums of line bundles computed on any symmetric integer
intersection lattice `(ℤʳ, Q)`. -/
theorem psun_fractional_instanton_first_principles_master :
    (∀ {N : ℕ}, 1 ≤ N →
      Matrix.trace (fundCocharacter N) = 0 ∧
      Matrix.trace (fundCocharacter N * fundCocharacter N) = (N : ℂ) * ((N : ℂ) - 1) ∧
      (∀ t : ℝ, psuNLoop N t ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
      psuNLoop N 1 = Complex.exp (2 * π * I / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) ∧
      (∀ k : ℤ, psuNLoop N (k : ℝ) = 1 ↔ (N : ℤ) ∣ k)) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ (lam : Fin N → ℤ) (k : ℤ),
      (∑ i : Fin N, lam i) ≡ k [ZMOD (N : ℤ)] →
      ∃ m : ℤ,
        -(1 / 2 : ℚ) * Matrix.trace (tracelessCoweight N lam * tracelessCoweight N lam) -
          (-(((N : ℚ) - 1) / (2 * (N : ℚ))) * (k : ℚ) ^ 2) = (m : ℚ)) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ,
      psuNInstantonDensity N F =
        c2ChernWeilDensity N F - (((N : ℂ) - 1) / (2 * (N : ℂ))) * c1SqChernWeilDensity N F) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ (n : THooftFluxTensor),
      (∀ μ x, thooftTransition N n μ x ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
      (∀ μ ν x,
        thooftTransition N n μ (shiftCoord x ν) * thooftTransition N n ν x =
          Complex.exp (2 * π * I * (n.val μ ν : ℂ) / (N : ℂ)) •
            (thooftTransition N n ν (shiftCoord x μ) * thooftTransition N n μ x)) ∧
      thooftChernWeilIntegral N n = (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ)) ∧
    (∀ {N r : ℕ}, 1 ≤ N → ∀ (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm →
      (∀ (B : Fin r → ℤ) (c : Fin N → Fin r → ℤ),
        (∀ a : Fin r, totalFlux c a ≡ B a [ZMOD (N : ℤ)]) →
        ∃ m : ℤ, psunChernWeilInstanton N Q c - psunFracInstanton N Q B = (m : ℚ)) ∧
      (∀ B : Fin r → ℤ,
        totalFlux (minimalLineLift N B) = B ∧
        c2OfLineSum Q (minimalLineLift N B) = 0 ∧
        psunChernWeilInstanton N Q (minimalLineLift N B) = psunFracInstanton N Q B)) :=
  ⟨fun hN => ⟨fundCocharacter_trace hN, fundCocharacter_trace_sq hN,
      psuNLoop_mem_specialUnitaryGroup hN, psuNLoop_at_one hN, psuNLoop_eq_one_iff hN⟩,
   fun hN lam _k hk => tracelessCoweight_chernWeil_mod_int hN lam hk,
   fun hN F => nonabelian_uN_lift_bogomolov_density hN F,
   fun hN n => ⟨thooftTransition_mem_SU hN n, thooftTransition_cocycle hN n,
      thooftChernWeilIntegral_eq_psunFracInstanton hN n⟩,
   fun hN _Q hSymm => ⟨fun B c hflux =>
        psunChernWeilInstanton_mod_int_eq_psunFracInstanton hN hSymm B c hflux,
      fun B => minimalLineLift_exact hN hSymm B⟩⟩

/-- **First-Principles `SO(N)` & `PSO(N)` Fractional-Instanton Master Theorem:**
Derives the fractional instanton numbers of `SO(3)`, `SO(2k + 1)` (`k ≥ 2`), `PSO(4k + 2)`, and
`PSO(4k)` from basic-coroot trace normalization, spinor weight pairings, and maximal-torus
Chern–Weil formulas, proving exact equality modulo `ℤ` with `PSUNFractionalInstantons4D` and
orthogonal Cartan triality invariance of `PSO(8)`. -/
theorem pso_fractional_instanton_first_principles_master :
    (∀ {m : ℕ}, 2 ≤ m →
      vecTraceSq so3BasicCoroot = 8 ∧ vecTraceSq (longBasicCoroot m) = 4) ∧
    (∀ {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}, Q.IsSymm →
      ∀ (x : Fin 1 → Fin r → ℤ) (w₂ : Fin r → ℤ),
        (∀ c, w2OfEulerClasses x c ≡ w₂ c [ZMOD 2]) →
        so3ChernWeilInstanton Q x = psunFracInstanton 2 Q (w2OfEulerClasses x) ∧
        ∃ m : ℤ, so3ChernWeilInstanton Q x - so3FracInstanton Q w₂ = (m : ℚ)) ∧
    (∀ {k r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}, Q.IsSymm →
      ∀ (x : Fin k → Fin r → ℤ) (w₂ : Fin r → ℤ),
        (∀ c, w2OfEulerClasses x c ≡ w₂ c [ZMOD 2]) →
        ∃ m : ℤ, soOddChernWeilInstanton Q x - soOddFracInstanton Q w₂ = (m : ℚ)) ∧
    (∀ (k : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm →
      ∀ (u : Fin (2 * k + 1) → Fin r → ℤ),
        (∀ a b c, u a c ≡ u b c [ZMOD 2]) →
        ∀ w₂ : Fin r → ℤ, (∀ c, pso4kPlus2SpinorFlux u c ≡ w₂ c [ZMOD 4]) →
        ∃ m : ℤ,
          psoEvenChernWeilInstanton (2 * k + 1) Q u - pso4kPlus2FracInstanton k Q w₂ = (m : ℚ)) ∧
    (∀ {k r : ℕ} (hk : 1 ≤ k) (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm →
      ∀ (base : Fin r → ℤ) (m : Fin (2 * k) → Fin r → ℤ) (B_s B_c : Fin r → ℤ),
        (∀ c, pso4kChiralFluxS k base m c ≡ B_s c [ZMOD 2]) →
        (∀ c, pso4kChiralFluxC k hk base m c ≡ B_c c [ZMOD 2]) →
        ∃ m_int : ℤ,
          psoEvenChernWeilInstanton (2 * k) Q (fun a => base + (2 : ℤ) • m a) -
            pso4kFracInstanton k Q B_s B_c = (m_int : ℚ)) ∧
    (∀ {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}, Q.IsSymm → ∀ h : Fin 4 → Fin r → ℚ,
      trialityMatrixᵀ * trialityMatrix = 1 ∧
      (∑ a : Fin 4, quadFormRat Q (fun c => ∑ b : Fin 4, trialityMatrix a b * h b c)) =
        ∑ a : Fin 4, quadFormRat Q (h a)) :=
  ⟨fun hm => ⟨(basicCoroot_normalization_jump hm).1, (basicCoroot_normalization_jump hm).2.1⟩,
   fun hSymm x w₂ hw =>
     ⟨(so3ChernWeilInstanton_derivation hSymm x w₂ hw).2.1,
      (so3ChernWeilInstanton_derivation hSymm x w₂ hw).2.2⟩,
   fun hSymm x w₂ hw => (soOddChernWeilInstanton_derivation hSymm x w₂ hw).2,
   fun k {_r} _Q hSymm u hpar w₂ hw => pso4kPlus2ChernWeilInstanton_mod_int k hSymm u hpar w₂ hw,
   fun hk _Q hSymm base m Bs Bc hs hc => pso4kChernWeilInstanton_mod_int hk hSymm base m Bs Bc hs hc,
   fun hSymm h => pso8_triality_orthogonal_invariant hSymm h⟩

/-- **Concrete First-Principles Witnesses (`T⁴`, `S² × S²`, `ℂℙ²`):**
Non-vacuous evaluations of the first-principles Chern–Weil constructions for `SU(2)/ℤ₂`,
`SU(3)/ℤ₃`, `SU(4)/ℤ₄`, `PSO(10)`, and `PSO(8)` on `T⁴`, `S² × S²`, and `ℂℙ²`. -/
theorem fractional_instanton_concrete_witnesses :
    -- SU(2)/ℤ₂ on T⁴ (Lebesgue integral), S² × S², and ℂℙ² (quarter-instanton)
    (thooftChernWeilIntegral 2 t4UnitFluxTensor = -(1 / 2 : ℝ) ∧
      psunChernWeilInstanton 2 s2xs2Form (minimalLineLift 2 s2xs2UnitFlux) = -(1 / 2 : ℚ) ∧
      psunChernWeilInstanton 2 cp2Form (minimalLineLift 2 cp2UnitFlux) = -(1 / 4 : ℚ) ∧
      so3ChernWeilInstanton cp2Form (fun _ => cp2UnitFlux) = -(1 / 4 : ℚ)) ∧
    -- SU(3)/ℤ₃ on T⁴ (Lebesgue integral), S² × S², and ℂℙ²
    (thooftChernWeilIntegral 3 t4UnitFluxTensor = -(2 / 3 : ℝ) ∧
      psunChernWeilInstanton 3 s2xs2Form (minimalLineLift 3 s2xs2UnitFlux) = -(2 / 3 : ℚ) ∧
      psunChernWeilInstanton 3 cp2Form (minimalLineLift 3 cp2UnitFlux) = -(1 / 3 : ℚ)) ∧
    -- SU(4)/ℤ₄ = PSO(6) on T⁴ (Lebesgue integral), S² × S², and ℂℙ²
    (thooftChernWeilIntegral 4 t4UnitFluxTensor = -(3 / 4 : ℝ) ∧
      psunChernWeilInstanton 4 s2xs2Form (minimalLineLift 4 s2xs2UnitFlux) = -(3 / 4 : ℚ) ∧
      psunChernWeilInstanton 4 cp2Form (minimalLineLift 4 cp2UnitFlux) = -(3 / 8 : ℚ) ∧
      psoEvenChernWeilInstanton 3 cp2Form (fun _ => cp2UnitFlux) = -(3 / 8 : ℚ)) ∧
    -- PSO(10) on S² × S² and ℂℙ²
    (psoEvenChernWeilInstanton 5 s2xs2Form (fun _ => s2xs2UnitFlux) = -(5 / 4 : ℚ) ∧
      psoEvenChernWeilInstanton 5 cp2Form (fun _ => cp2UnitFlux) = -(5 / 8 : ℚ)) ∧
    -- PSO(8) on S² × S² and ℂℙ²
    (psoEvenChernWeilInstanton 4 s2xs2Form (fun _ => s2xs2UnitFlux) = -(1 : ℚ) ∧
      psoEvenChernWeilInstanton 4 cp2Form (fun _ => cp2UnitFlux) = -(1 / 2 : ℚ) ∧
      pso4kFracInstanton 2 s2xs2Form s2xs2UnitFlux 0 = -(1 : ℚ)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [thooftChernWeilIntegral_unit (by omega)]; norm_num
  · rw [(minimalLineLift_exact (by omega) s2xs2Form_isSymm _).2.2]
    unfold psunFracInstanton; rw [s2xs2_pontryagin_unit]; norm_num
  · rw [(minimalLineLift_exact (by omega) cp2Form_isSymm _).2.2]
    unfold psunFracInstanton; rw [cp2_pontryagin_unit]; norm_num
  · unfold so3ChernWeilInstanton p1OfEulerClasses; simp [cp2_pontryagin_unit]
  · rw [thooftChernWeilIntegral_unit (by omega)]; norm_num
  · rw [(minimalLineLift_exact (by omega) s2xs2Form_isSymm _).2.2]
    unfold psunFracInstanton; rw [s2xs2_pontryagin_unit]; norm_num
  · rw [(minimalLineLift_exact (by omega) cp2Form_isSymm _).2.2]
    unfold psunFracInstanton; rw [cp2_pontryagin_unit]; norm_num
  · rw [thooftChernWeilIntegral_unit (by omega)]; norm_num
  · rw [(minimalLineLift_exact (by omega) s2xs2Form_isSymm _).2.2]
    unfold psunFracInstanton; rw [s2xs2_pontryagin_unit]; norm_num
  · rw [(minimalLineLift_exact (by omega) cp2Form_isSymm _).2.2]
    unfold psunFracInstanton; rw [cp2_pontryagin_unit]; norm_num
  · rw [(pso4kPlus2_uniform_witness 1 cp2Form cp2UnitFlux).2]
    unfold pso4kPlus2FracInstanton; rw [cp2_pontryagin_unit]; norm_num
  · rw [(pso4kPlus2_uniform_witness 2 s2xs2Form s2xs2UnitFlux).2]
    unfold pso4kPlus2FracInstanton; rw [s2xs2_pontryagin_unit]; norm_num
  · rw [(pso4kPlus2_uniform_witness 2 cp2Form cp2UnitFlux).2]
    unfold pso4kPlus2FracInstanton; rw [cp2_pontryagin_unit]; norm_num
  · rw [psoEvenChernWeilInstanton_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, s2xs2_pontryagin_unit]; norm_num
  · rw [psoEvenChernWeilInstanton_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, cp2_pontryagin_unit]; norm_num
  · rw [(pso4kFracInstanton_properties 2 s2xs2Form_isSymm s2xs2UnitFlux 0 0 0).2.2.2.2.2]
    norm_num

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
