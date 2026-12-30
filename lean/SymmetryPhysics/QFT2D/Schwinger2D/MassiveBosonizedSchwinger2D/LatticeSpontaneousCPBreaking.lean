/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeLROAndPurePhases
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Subsequential Infinite-Volume Spontaneous CP Breaking at `θ = π` on the 2D Lattice Cosine Model

Extracts subsequential infinite-volume `ℤ²` broken-symmetry correlation-function limits (`S_+ ≠ S_-`)
and uniform long-range order at `θ = π` from the periodic torus Gibbs measures `latCosineMeasure (4 * k)`
and their conditioned pure phases `latCosinePlusMeasure` / `latCosineMinusMeasure`:

1. **Infinite-volume broken CP correlation limits (`exists_infinite_volume_cp_breaking_states`):**
   for any `m_γ > 0, β > 0`, there exist `κ₀ ≥ 0` and (for every `κ ≥ κ₀`) `μ₀ ≥ max 1 (4 * κ / β²)`
   such that for all `μ ≥ μ₀`, a single subsequence `4 * (sub j + 1) → ∞` yields three
   infinite-volume `ℤ²` correlation-function limits `S_+, S_-, S_sym` on finite-product observables
   with:
   - `S_-^{(n)} = (-1)^n S_+^{(n)}` and `S_sym^{(n)} = (1 / 2) S_+^{(n)} + (1 / 2) S_-^{(n)}`;
   - exact normalization, permutation invariance, `ℤ²`-translation invariance, and coordinate-swap
     invariance;
   - spontaneous CP breaking (`S_+ ≠ S_-`):
     `S_+^{(1)}(![z]) ≥ ssbMagConst m_γ β > 0 > -ssbMagConst m_γ β ≥ S_-^{(1)}(![z])` and
     `S_sym^{(1)}(![z]) = 0`;
   - uniform infinite-volume long-range order:
     `∀ x y : ℤ × ℤ, S_sym^{(2)}(![x, y]) ≥ (π / (2 * β))² / 2`.
   Note that `S_+`, `S_-`, and `S_sym` are subsequential correlation-function limits of finite-volume
   lattice expectations on finite-product observables; no infinite-volume probability measure and no
   Gibbs/DLR condition is proved for `S_+` and `S_-`.
2. **Coupling normalization scope:** because `latCosineAction` has kinetic factor `κ / 2`, rescaling
   `φ ↦ φ / √κ` yields effective sine-Gordon coupling `β² / κ`. The Peierls threshold requires
   sufficiently large lattice stiffness `κ ≥ κ₀(m_γ, β)` (equivalently small effective coupling
   `β² / κ` on the fixed-cutoff lattice) and does NOT reach the critical continuum Schwinger
   coupling `β² / κ = 4π` at `κ = 1`.
3. **Classical vs. quantum `θ = π` threshold separation (`classical_vs_quantum_cp_threshold_separation`):**
   verifies `1 / (2 e^γ √π) < 1 / 5 < 3335 / 10000`, recording that in continuum `QED₂` the
   classical tree-level curvature sign-change `m_γ / (2 e^γ) ≈ 0.1586 e` is strictly below the
   quantum critical point `m_f ≈ 0.3335 e` (Dempsey, Klebanov, Pufu, Zan, `arXiv:2311.04738`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Modular embedding of `ℤ × ℤ` into the periodic lattice `Lat2D (4 * k)` (`k ≥ 1`). -/
def z2ToLat (k : ℕ) (hk : 1 ≤ k) (z : ℤ × ℤ) : Lat2D (4 * k) :=
  (⟨Int.toNat (z.1 % (4 * k : ℤ)), by
      have h4k : (0 : ℤ) < (4 * k : ℤ) := by omega
      have h1 := Int.emod_nonneg z.1 h4k.ne'
      have h2 := Int.emod_lt_of_pos z.1 h4k
      omega⟩,
   ⟨Int.toNat (z.2 % (4 * k : ℤ)), by
      have h4k : (0 : ℤ) < (4 * k : ℤ) := by omega
      have h1 := Int.emod_nonneg z.2 h4k.ne'
      have h2 := Int.emod_lt_of_pos z.2 h4k
      omega⟩)

private lemma z2ToLat_add (k : ℕ) (hk : 1 ≤ k) (a z : ℤ × ℤ) :
    z2ToLat k hk (z.1 + a.1, z.2 + a.2) = latShiftSite (z2ToLat k hk a) (z2ToLat k hk z) := by
  have h4k : (0 : ℤ) < (4 * k : ℤ) := by omega
  have hmod : ∀ u v : ℤ,
      Int.toNat ((u + v) % (4 * k : ℤ)) = (Int.toNat (u % (4 * k : ℤ)) + Int.toNat (v % (4 * k : ℤ))) % (4 * k) := fun u v => by
    have hu0 := Int.emod_nonneg u h4k.ne'
    have hv0 := Int.emod_nonneg v h4k.ne'
    have huv0 := Int.emod_nonneg (u + v) h4k.ne'
    have hZ : (((Int.toNat ((u + v) % (4 * k : ℤ)) : ℕ) : ℤ)) =
        ((((Int.toNat (u % (4 * k : ℤ)) + Int.toNat (v % (4 * k : ℤ))) % (4 * k) : ℕ) : ℤ)) := by
      rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg huv0, Int.toNat_of_nonneg hu0,
        Int.toNat_of_nonneg hv0]
      push_cast; exact Int.add_emod u v (4 * (k : ℤ))
    exact Int.ofNat.inj hZ
  apply Prod.ext <;> [apply Fin.ext; apply Fin.ext] <;> dsimp [z2ToLat, latShiftSite]
  · exact hmod z.1 a.1
  · exact hmod z.2 a.2

private lemma z2ToLat_swap (k : ℕ) (hk : 1 ≤ k) (z : ℤ × ℤ) :
    z2ToLat k hk (z.2, z.1) = ((z2ToLat k hk z).2, (z2ToLat k hk z).1) := rfl

/-- Uniform `n`-point correlation bound for the pure-phase `+` measure `latCosinePlusMeasure`. -/
private lemma abs_integral_prod_latCosinePlus_le {k : ℕ} (hk : 1 ≤ k) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (n : ℕ) (x : Fin n → Lat2D (4 * k)) :
    |∫ φ : LatField (4 * k), (∏ i : Fin n, φ (x i)) ∂latCosinePlusMeasure (4 * k) κ m_γ μ β| ≤
      2 * ssbCorrBound m_γ β n := by
  let P := latCosineMeasure (4 * k) κ m_γ μ β Real.pi
  have h4k : 1 ≤ 4 * k := by omega
  have _ := isProbabilityMeasure_latCosineMeasure (4 * k) hκ hm μ β Real.pi
  rw [integral_latCosinePlus_eq h4k hκ hm μ β, abs_mul, abs_of_pos zero_lt_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hint := integrable_prod_latCosineMeasure hκ hm μ β Real.pi n x
  have h1 : |∫ φ in {φ : LatField (4 * k) | 0 < latSumField φ}, (∏ i : Fin n, φ (x i)) ∂P| ≤
      ∫ φ in {φ : LatField (4 * k) | 0 < latSumField φ}, |∏ i : Fin n, φ (x i)| ∂P := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := P.restrict {φ : LatField (4 * k) | 0 < latSumField φ})
        (fun φ => ∏ i : Fin n, φ (x i))
  have h2 : ∫ φ in {φ : LatField (4 * k) | 0 < latSumField φ}, |∏ i : Fin n, φ (x i)| ∂P ≤
      ∫ φ, |∏ i : Fin n, φ (x i)| ∂P :=
    setIntegral_le_integral hint.abs (Eventually.of_forall fun _ => abs_nonneg _)
  refine (h1.trans h2).trans ?_
  by_cases hn : n = 0
  · subst hn; simp [ssbCorrBound]
  · have hpow_int : ∀ i : Fin n, Integrable (fun φ : LatField (4 * k) => (φ (x i)) ^ (2 * n)) P := fun i =>
      (integrable_abs_pow_latCosineMeasure hκ hm μ β Real.pi (x i) (2 * n)).congr
        (Eventually.of_forall fun φ => by dsimp only; rw [pow_mul, sq_abs, ← pow_mul])
    have hterm_int : ∀ i : Fin n, Integrable (fun φ : LatField (4 * k) => 1 + (φ (x i)) ^ (2 * n)) P := fun i =>
      (integrable_const 1).add (hpow_int i)
    have hdom : Integrable (fun φ : LatField (4 * k) => ∑ i : Fin n, (1 + (φ (x i)) ^ (2 * n))) P :=
      integrable_finsetSum Finset.univ fun i _ => hterm_int i
    refine (integral_mono hint.abs hdom fun φ =>
      abs_prod_le_sum_one_add_pow_two_mul (by omega) fun i => φ (x i)).trans ?_
    rw [integral_finsetSum Finset.univ fun i _ => hterm_int i]
    have hsum_le : ∑ i : Fin n, ∫ φ, (1 + (φ (x i)) ^ (2 * n)) ∂P ≤ (n : ℝ) * (1 + ssbEvenMomentBound m_γ β n) := by
      calc ∑ i : Fin n, ∫ φ, (1 + (φ (x i)) ^ (2 * n)) ∂P
          ≤ ∑ _i : Fin n, (1 + ssbEvenMomentBound m_γ β n) := Finset.sum_le_sum fun i _ => by
            rw [integral_add (integrable_const 1) (hpow_int i), integral_const, probReal_univ, one_smul]
            have hmom' := latCosine_site_even_moment_le_4k hk hκ hm hβ hμ1 hμκ (x i) n
            linarith
        _ = (n : ℝ) * (1 + ssbEvenMomentBound m_γ β n) := by simp; ring
    exact hsum_le.trans (le_max_right _ _)

/-- Exact `ℤ²`-translation, coordinate-swap, and CP-flip identities for `latCosinePlusMeasure`
and `latCosineMinusMeasure` correlations. -/
private lemma latCosinePlus_corr_symmetries {k : ℕ} (hk : 1 ≤ k) {κ m_γ : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m_γ) (μ β : ℝ) (n : ℕ) (x : Fin n → ℤ × ℤ) :
    (∀ a : ℤ × ℤ,
      ∫ φ : LatField (4 * k), (∏ i : Fin n, φ (z2ToLat k hk ((x i).1 + a.1, (x i).2 + a.2)))
          ∂latCosinePlusMeasure (4 * k) κ m_γ μ β =
        ∫ φ : LatField (4 * k), (∏ i : Fin n, φ (z2ToLat k hk (x i)))
          ∂latCosinePlusMeasure (4 * k) κ m_γ μ β) ∧
    (∫ φ : LatField (4 * k), (∏ i : Fin n, φ (z2ToLat k hk ((x i).2, (x i).1)))
          ∂latCosinePlusMeasure (4 * k) κ m_γ μ β =
        ∫ φ : LatField (4 * k), (∏ i : Fin n, φ (z2ToLat k hk (x i)))
          ∂latCosinePlusMeasure (4 * k) κ m_γ μ β) ∧
    (∫ φ : LatField (4 * k), (∏ i : Fin n, φ (z2ToLat k hk (x i)))
          ∂latCosineMinusMeasure (4 * k) κ m_γ μ β =
        (-1 : ℝ) ^ n * ∫ φ : LatField (4 * k), (∏ i : Fin n, φ (z2ToLat k hk (x i)))
          ∂latCosinePlusMeasure (4 * k) κ m_γ μ β) := by
  have h4k : 1 ≤ 4 * k := by omega
  let μp := latCosinePlusMeasure (4 * k) κ m_γ μ β
  let μm := latCosineMinusMeasure (4 * k) κ m_γ μ β
  refine ⟨fun a => ?_, ?_, ?_⟩
  · let sa := z2ToLat k hk a
    let sb := z2ToLat k hk (-a.1, -a.2)
    let σ : Lat2D (4 * k) ≃ Lat2D (4 * k) :=
      { toFun := latShiftSite sa, invFun := latShiftSite sb
        left_inv := fun ⟨i, j⟩ => by
          have h4kZ : (0 : ℤ) < (4 * k : ℤ) := by omega
          have hinv : ∀ (u : Fin (4 * k)) (t : ℤ),
              ((u.1 + Int.toNat (t % (4 * k : ℤ))) % (4 * k) + Int.toNat ((-t) % (4 * k : ℤ))) % (4 * k) = u.1 := fun u t => by
            have ht0 := Int.emod_nonneg t h4kZ.ne'; have hnt0 := Int.emod_nonneg (-t) h4kZ.ne'
            have hZ : (((((u.1 + Int.toNat (t % (4 * k : ℤ))) % (4 * k) + Int.toNat ((-t) % (4 * k : ℤ))) % (4 * k) : ℕ) : ℤ)) = (u.1 : ℤ) := by
              rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod, Int.natCast_add,
                Int.toNat_of_nonneg ht0, Int.toNat_of_nonneg hnt0]
              push_cast
              rw [Int.emod_add_emod, Int.add_emod_emod, Int.add_right_comm, Int.add_emod_emod,
                show (u.1 : ℤ) + -t + t = (u.1 : ℤ) by ring,
                Int.emod_eq_of_lt (Int.natCast_nonneg u.1) (by exact_mod_cast u.2)]
            exact Int.ofNat.inj hZ
          apply Prod.ext <;> [apply Fin.ext; apply Fin.ext] <;> dsimp [latShiftSite, sa, sb, z2ToLat]
          · exact hinv i a.1
          · exact hinv j a.2
        right_inv := fun ⟨i, j⟩ => by
          have h4kZ : (0 : ℤ) < (4 * k : ℤ) := by omega
          have hinv : ∀ (u : Fin (4 * k)) (t : ℤ),
              ((u.1 + Int.toNat ((-t) % (4 * k : ℤ))) % (4 * k) + Int.toNat (t % (4 * k : ℤ))) % (4 * k) = u.1 := fun u t => by
            have ht0 := Int.emod_nonneg t h4kZ.ne'; have hnt0 := Int.emod_nonneg (-t) h4kZ.ne'
            have hZ : (((((u.1 + Int.toNat ((-t) % (4 * k : ℤ))) % (4 * k) + Int.toNat (t % (4 * k : ℤ))) % (4 * k) : ℕ) : ℤ)) = (u.1 : ℤ) := by
              rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod, Int.natCast_add,
                Int.toNat_of_nonneg ht0, Int.toNat_of_nonneg hnt0]
              push_cast
              rw [Int.emod_add_emod, Int.add_emod_emod, Int.add_right_comm, Int.add_emod_emod,
                show (u.1 : ℤ) + t + -t = (u.1 : ℤ) by ring,
                Int.emod_eq_of_lt (Int.natCast_nonneg u.1) (by exact_mod_cast u.2)]
            exact Int.ofNat.inj hZ
          apply Prod.ext <;> [apply Fin.ext; apply Fin.ext] <;> dsimp [latShiftSite, sa, sb, z2ToLat]
          · exact hinv i a.1
          · exact hinv j a.2 }
    have hkin : ∀ φ : LatField (4 * k), latKinAction κ (fun y => φ (σ y)) = latKinAction κ φ := fun φ => by
      unfold latKinAction; congr 1
      refine Fintype.sum_equiv σ _ _ fun ⟨i, j⟩ => ?_
      have hs1 : σ (finSuccMod i, j) = (finSuccMod (σ (i, j)).1, (σ (i, j)).2) := by
        apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [σ, latShiftSite, finSuccMod]
        simp only [Nat.mod_add_mod]; congr 1; ring
      have hs2 : σ (i, finSuccMod j) = ((σ (i, j)).1, finSuccMod (σ (i, j)).2) := by
        apply Prod.ext <;> [rfl; apply Fin.ext]; dsimp [σ, latShiftSite, finSuccMod]
        simp only [Nat.mod_add_mod]; congr 1; ring
      dsimp only; rw [hs1, hs2]
    let E : LatField (4 * k) ≃ᵐ LatField (4 * k) := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).symm
    have hmp : MeasurePreserving E μp μp := ⟨E.measurable, latCosinePlusMeasure_map_equiv h4k σ hκ hm μ β hkin⟩
    have hcomp := hmp.integral_comp' (f := E) (g := fun φ : LatField (4 * k) => ∏ i : Fin n, φ (z2ToLat k hk (x i)))
    refine (integral_congr_ae (Eventually.of_forall fun φ => Finset.prod_congr rfl fun i _ => ?_)).trans hcomp
    rw [z2ToLat_add k hk a (x i)]; simp [E, MeasurableEquiv.piCongrLeft, σ, sa]
  · let σ : Lat2D (4 * k) ≃ Lat2D (4 * k) := ⟨fun y => (y.2, y.1), fun y => (y.2, y.1), fun _ => rfl, fun _ => rfl⟩
    have hkin : ∀ φ : LatField (4 * k), latKinAction κ (fun y => φ (σ y)) = latKinAction κ φ := fun φ => by
      unfold latKinAction; congr 1
      exact Fintype.sum_equiv σ _ _ fun ⟨i, j⟩ => by dsimp [σ]; ring
    let E : LatField (4 * k) ≃ᵐ LatField (4 * k) := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).symm
    have hmp : MeasurePreserving E μp μp := ⟨E.measurable, latCosinePlusMeasure_map_equiv h4k σ hκ hm μ β hkin⟩
    have hcomp := hmp.integral_comp' (f := E) (g := fun φ : LatField (4 * k) => ∏ i : Fin n, φ (z2ToLat k hk (x i)))
    refine (integral_congr_ae (Eventually.of_forall fun φ => Finset.prod_congr rfl fun i _ => ?_)).trans hcomp
    rw [z2ToLat_swap]; simp [E, MeasurableEquiv.piCongrLeft, σ]
  · have hmp : MeasurePreserving (fun φ : LatField (4 * k) => -φ) μp μm :=
      ⟨measurable_pi_lambda _ fun y => (measurable_pi_apply y).neg, latCosinePlusMeasure_map_neg h4k hκ hm μ β⟩
    rw [← hmp.integral_comp' (f := MeasurableEquiv.neg (LatField (4 * k)))
      (g := fun φ : LatField (4 * k) => ∏ i : Fin n, φ (z2ToLat k hk (x i)))]
    have heq : (fun φ : LatField (4 * k) => ∏ i : Fin n, (-φ) (z2ToLat k hk (x i))) =
        fun φ => (-1 : ℝ) ^ n * ∏ i : Fin n, φ (z2ToLat k hk (x i)) := funext fun φ => by
      simp only [Pi.neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    simp only [MeasurableEquiv.neg_apply]; rw [heq, integral_const_mul]

/-- **Subsequential Infinite-Volume Spontaneous CP Breaking (`θ = π`) on the 2D Lattice Cosine Model:**
for any `m_γ > 0, β > 0`, there exist `κ₀ ≥ 0` and (for every `κ ≥ κ₀`) `μ₀ ≥ max 1 (4 * κ / β²)`
such that for every `μ ≥ μ₀`, a single subsequence `4 * (sub j + 1) → ∞` yields three
infinite-volume `ℤ²` correlation-function states `S_plus, S_minus, S_sym` with:
- simultaneous convergence of all `n`-point correlation functions of `μ_+`, `μ_-`, and `P`;
- exact normalization, permutation, `ℤ²`-translation, and coordinate-swap invariance;
- exact CP flip duality `S_minus n x = (-1)^n * S_plus n x` and convex decomposition
  `S_sym n x = (1 / 2) * S_plus n x + (1 / 2) * S_minus n x` with `S_sym 1 ![z] = 0`;
- **genuine broken CP symmetry (`S_plus ≠ S_minus`):**
  `S_plus 1 ![z] ≥ ssbMagConst m_γ β > 0 > -ssbMagConst m_γ β ≥ S_minus 1 ![z]`;
- **uniform infinite-volume long-range order:**
  `∀ x y : ℤ × ℤ, S_sym 2 ![x, y] ≥ (π / (2 * β))² / 2`.

Scope note: `S_plus`, `S_minus`, and `S_sym` are subsequential correlation-function limits on
finite-product observables; no infinite-volume probability measure and no Gibbs/DLR condition is
proved for `S_plus` and `S_minus`. Moreover, because `latCosineAction` has kinetic factor `κ / 2`,
the effective sine-Gordon coupling is `β² / κ`; thus `κ ≥ κ₀(m_γ, β)` corresponds to small
effective coupling `β² / κ` on the fixed-cutoff 2D lattice (and does NOT reach `β² / κ = 4π` at
`κ = 1`). -/
theorem exists_infinite_volume_cp_breaking_states {m_γ β : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) :
    ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ μ₀ : ℝ, 1 ≤ μ₀ ∧ 4 * κ / β ^ 2 ≤ μ₀ ∧ ∀ μ : ℝ, μ₀ ≤ μ →
        ∃ (sub : ℕ → ℕ) (S_plus S_minus S_sym : ∀ n : ℕ, (Fin n → ℤ × ℤ) → ℝ),
          StrictMono sub ∧
          (∀ n (x : Fin n → ℤ × ℤ),
            Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
                (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
                ∂latCosinePlusMeasure (4 * (sub j + 1)) κ m_γ μ β)
              atTop (nhds (S_plus n x)) ∧
            Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
                (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
                ∂latCosineMinusMeasure (4 * (sub j + 1)) κ m_γ μ β)
              atTop (nhds (S_minus n x)) ∧
            Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
                (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
                ∂latCosineMeasure (4 * (sub j + 1)) κ m_γ μ β Real.pi)
              atTop (nhds (S_sym n x))) ∧
          (∀ x : Fin 0 → ℤ × ℤ, S_plus 0 x = 1 ∧ S_minus 0 x = 1 ∧ S_sym 0 x = 1) ∧
          (∀ n (x : Fin n → ℤ × ℤ), S_minus n x = (-1 : ℝ) ^ n * S_plus n x) ∧
          (∀ n (x : Fin n → ℤ × ℤ), S_sym n x = (1 / 2 : ℝ) * S_plus n x + (1 / 2 : ℝ) * S_minus n x) ∧
          (∀ n (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ),
            S_plus n (fun i => ((x i).1 + a.1, (x i).2 + a.2)) = S_plus n x) ∧
          (∀ n (x : Fin n → ℤ × ℤ),
            S_plus n (fun i => ((x i).2, (x i).1)) = S_plus n x) ∧
          (∀ n (x : Fin n → ℤ × ℤ) (σ : Equiv.Perm (Fin n)), S_plus n (x ∘ σ) = S_plus n x) ∧
          (∀ z : ℤ × ℤ, ssbMagConst m_γ β ≤ S_plus 1 ![z] ∧
            S_minus 1 ![z] ≤ -ssbMagConst m_γ β ∧ S_sym 1 ![z] = 0) ∧
          S_plus ≠ S_minus ∧
          (∀ x y : ℤ × ℤ, (Real.pi / (2 * β)) ^ 2 / 2 ≤ S_sym 2 ![x, y]) := by
  obtain ⟨κ₀, hκ₀, hthr⟩ := latCosine_uniform_lro hm hβ
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨μ₀, hμ₀1, hμ₀κ, hlro⟩ := hthr κ hκ
  refine ⟨μ₀, hμ₀1, hμ₀κ, fun μ hμ => ?_⟩
  have hκ_nn : 0 ≤ κ := hκ₀.trans hκ
  have hμ1 : 1 ≤ μ := hμ₀1.trans hμ
  have hμκ : 4 * κ / β ^ 2 ≤ μ := hμ₀κ.trans hμ
  let Q := Σ n : ℕ, Fin n → ℤ × ℤ
  let B : Q → ℝ := fun q => 2 * ssbCorrBound m_γ β q.1
  let K := Π q : Q, Set.Icc (-(B q)) (B q)
  have _ : ∀ q : Q, CompactSpace (Set.Icc (-(B q)) (B q)) := fun q => isCompact_iff_compactSpace.mp isCompact_Icc
  let seq : ℕ → K := fun j q =>
    ⟨∫ φ : LatField (4 * (j + 1)), (∏ i : Fin q.1, φ (z2ToLat (j + 1) (by omega) (q.2 i)))
        ∂latCosinePlusMeasure (4 * (j + 1)) κ m_γ μ β,
      abs_le.mp (abs_integral_prod_latCosinePlus_le (k := j + 1) (by omega) hκ_nn hm hβ hμ1 hμκ q.1
        (fun i => z2ToLat (j + 1) (by omega) (q.2 i)))⟩
  obtain ⟨limK, _, sub, hsub_mono, hlim⟩ :=
    (isCompact_univ (X := K)).isSeqCompact (fun j => Set.mem_univ (seq j))
  let S_plus : ∀ n : ℕ, (Fin n → ℤ × ℤ) → ℝ := fun n x => (limK ⟨n, x⟩).1
  let S_minus : ∀ n : ℕ, (Fin n → ℤ × ℤ) → ℝ := fun n x => (-1 : ℝ) ^ n * S_plus n x
  let S_sym : ∀ n : ℕ, (Fin n → ℤ × ℤ) → ℝ := fun n x => (1 / 2 : ℝ) * S_plus n x + (1 / 2 : ℝ) * S_minus n x
  have htend_plus : ∀ n (x : Fin n → ℤ × ℤ),
      Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
          (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
          ∂latCosinePlusMeasure (4 * (sub j + 1)) κ m_γ μ β) atTop (nhds (S_plus n x)) := fun n x => by
    have h1 := ((continuous_apply (⟨n, x⟩ : Q)).continuousAt.tendsto.comp hlim)
    exact (continuous_subtype_val.continuousAt.tendsto.comp h1)
  have htend_minus : ∀ n (x : Fin n → ℤ × ℤ),
      Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
          (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
          ∂latCosineMinusMeasure (4 * (sub j + 1)) κ m_γ μ β) atTop (nhds (S_minus n x)) := fun n x => by
    have h1 := (htend_plus n x).const_mul ((-1 : ℝ) ^ n)
    refine h1.congr fun j => ?_
    exact (latCosinePlus_corr_symmetries (k := sub j + 1) (by omega) hκ_nn hm μ β n x).2.2.symm
  have htend_sym : ∀ n (x : Fin n → ℤ × ℤ),
      Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
          (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
          ∂latCosineMeasure (4 * (sub j + 1)) κ m_γ μ β Real.pi) atTop (nhds (S_sym n x)) := fun n x => by
    have h1 := ((htend_plus n x).const_mul (1 / 2 : ℝ)).add ((htend_minus n x).const_mul (1 / 2 : ℝ))
    refine h1.congr fun j => ?_
    exact integral_latCosine_eq_avg_plus_minus (N := 4 * (sub j + 1)) (by omega) hκ_nn hm μ β
      (integrable_prod_latCosineMeasure hκ_nn hm μ β Real.pi n (fun i => z2ToLat (sub j + 1) (by omega) (x i)))
  have hmag : ∀ z : ℤ × ℤ, ssbMagConst m_γ β ≤ S_plus 1 ![z] ∧
      S_minus 1 ![z] ≤ -ssbMagConst m_γ β ∧ S_sym 1 ![z] = 0 := fun z => by
    have h1 : ssbMagConst m_γ β ≤ S_plus 1 ![z] := ge_of_tendsto (htend_plus 1 ![z])
      (Eventually.of_forall fun j => by
        have h := (latCosinePlus_mag_ge (k := sub j + 1) (by omega) hκ_nn hm hβ hμ1 hμκ
          (hlro μ hμ (sub j + 1) (by omega)) (z2ToLat (sub j + 1) (by omega) z)).1
        simpa [Fin.prod_univ_one] using h)
    have h2 : S_minus 1 ![z] ≤ -ssbMagConst m_γ β := by dsimp [S_minus]; linarith
    have h3 : S_sym 1 ![z] = 0 := by dsimp [S_sym, S_minus]; ring
    exact ⟨h1, h2, h3⟩
  have hne : S_plus ≠ S_minus := fun heq => by
    have h0 := hmag (0, 0)
    have hval : S_plus 1 ![(0, 0)] = S_minus 1 ![(0, 0)] := congrFun (congrArg (fun f => f 1) heq) ![(0, 0)]
    linarith [ssbMagConst_pos hm hβ]
  refine ⟨sub, S_plus, S_minus, S_sym, hsub_mono, fun n x => ⟨htend_plus n x, htend_minus n x, htend_sym n x⟩,
    fun x => ?_, fun _ _ => rfl, fun _ _ => rfl, fun n x a => ?_, fun n x => ?_, fun n x σ => ?_,
    hmag, hne, fun x y => ?_⟩
  · have h0p : S_plus 0 x = 1 := tendsto_nhds_unique (htend_plus 0 x) (by
      refine tendsto_const_nhds.congr fun j => ?_
      have _ := isProbabilityMeasure_latCosinePlusMeasure (N := 4 * (sub j + 1)) (by omega) hκ_nn hm μ β
      simp)
    refine ⟨h0p, by dsimp [S_minus]; rw [h0p]; norm_num, by dsimp [S_sym, S_minus]; rw [h0p]; norm_num⟩
  · exact tendsto_nhds_unique (htend_plus n (fun i => ((x i).1 + a.1, (x i).2 + a.2)))
      ((htend_plus n x).congr fun j =>
        ((latCosinePlus_corr_symmetries (k := sub j + 1) (by omega) hκ_nn hm μ β n x).1 a).symm)
  · exact tendsto_nhds_unique (htend_plus n (fun i => ((x i).2, (x i).1)))
      ((htend_plus n x).congr fun j =>
        (latCosinePlus_corr_symmetries (k := sub j + 1) (by omega) hκ_nn hm μ β n x).2.1.symm)
  · exact tendsto_nhds_unique (htend_plus n (x ∘ σ))
      ((htend_plus n x).congr fun j => integral_congr_ae (Eventually.of_forall fun φ =>
        (Fintype.prod_equiv σ _ _ fun _ => rfl).symm))
  · exact ge_of_tendsto (htend_sym 2 ![x, y]) (Eventually.of_forall fun j => by
      have h := hlro μ hμ (sub j + 1) (by omega)
        (z2ToLat (sub j + 1) (by omega) x) (z2ToLat (sub j + 1) (by omega) y)
      simpa [Fin.prod_univ_two] using h)

/-- **Classical vs. Quantum `θ = π` Critical Threshold Separation (Dempsey–Klebanov–Pufu–Zan, `arXiv:2311.04738`):**
in continuum massive `QED₂` at `θ = π`, the classical tree-level double-well curvature sign-change
occurs at `m_f / e = m_γ / (2 e^γ e) = 1 / (2 e^γ √π) ≈ 0.1586 < 1 / 5`, strictly below the
known quantum critical transition `(m_f / e)_c ≈ 0.3335`. Thus the classical curvature sign-change
is strictly a tree-level threshold and NOT the quantum phase transition point. -/
theorem classical_vs_quantum_cp_threshold_separation :
    1 / (2 * Real.exp Real.eulerMascheroniConstant * Real.sqrt Real.pi) < 1 / 5 ∧
    (1 / 5 : ℝ) < 3335 / 10000 := by
  refine ⟨?_, by norm_num⟩
  have he : (3 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h2 : Real.exp (1 / 2) < Real.exp Real.eulerMascheroniConstant :=
      Real.exp_lt_exp.mpr Real.one_half_lt_eulerMascheroniConstant
    linarith
  have hsq : (17 / 10 : ℝ) < Real.sqrt Real.pi := by
    have hpi : (17 / 10 : ℝ) ^ 2 < Real.pi := by linarith [Real.pi_gt_three]
    have h := Real.sqrt_lt_sqrt (by positivity) hpi
    rwa [Real.sqrt_sq (by positivity)] at h
  have hprod : (5 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant * Real.sqrt Real.pi := by nlinarith
  rw [one_div_lt_one_div (by positivity) (by norm_num)]
  exact hprod

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
