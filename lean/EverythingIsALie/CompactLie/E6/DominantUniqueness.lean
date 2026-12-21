/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.KillingForm
import Mathlib.Algebra.Polynomial.Roots

/-!
# Concrete `E₆` Normalizer-to-Weyl Theorem, Orbit Classification, Dominant Uniqueness & Master Theorem

Builds directly on `CompactE6KillingForm` to prove:
1. **Normalizer-to-Weyl Theorem (`N_{CompactE6}(t₆) → W(E₆)`):** via linear independence of `27`-plet
   characters on `e6Char27` and an explicit unimodular `ℤ⁶` basis inside `e6Weights27`.
2. **Exact Cartan Orbit Classification (`e6_conj_cartan_iff_weyl`):** two arbitrary Cartan vectors
   (regular or singular) are `CompactE6`-conjugate iff they lie in the same `W(E₆)`-orbit (`51,840` elements).
3. **Unconditional Closed Dominant Weyl-Chamber Existence & Uniqueness (`e6_exists_unique_dominant_cartan`)**
   and the master theorem `compact_e6_cartan_conjugacy_master` with Freudenthal-de Vries sanity check.
-/

namespace EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. Character Linear Independence & Normalizer-to-Weyl Theorem (`N_{CompactE6}(t₆) → W(E₆)`) -/

private lemma phaseC_sum_eq_zero_imp {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    ∀ (c : ι → ℂ) (f : ι → ℝ), Set.InjOn f s → (∀ t : ℝ, ∑ i ∈ s, c i * phaseC (t * f i) = 0) →
      ∀ i ∈ s, c i = 0 := by
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ _ h; exact (Finset.notMem_empty _ h).elim
  | @insert a t ha ih =>
    intro c f hinj hsum
    have hshift (r : ℝ) : c a + ∑ i ∈ t, c i * phaseC (r * (f i - f a)) = 0 := by
      have h := congrArg (· * phaseC (-(r * f a))) (hsum r)
      rw [zero_mul, Finset.sum_insert ha, add_mul, mul_assoc, ← phaseC_add, add_neg_cancel, phaseC_zero, mul_one,
        Finset.sum_mul] at h
      rw [← h]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← phaseC_add]; congr 2; ring
    have hph_deriv (ω r : ℝ) : HasDerivAt (fun x : ℝ => phaseC (x * ω)) (((ω : ℂ) * Complex.I) * phaseC (r * ω)) r := by
      have h1 : HasDerivAt (fun x : ℝ => ((x * ω : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) r := by
        have hr : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
        refine ((hr.mul_const ((ω : ℂ) * Complex.I)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by push_cast; ring)).congr_deriv (by ring)
      simpa [phaseC, mul_comm, mul_assoc] using h1.cexp
    have hderiv (r : ℝ) : ∑ i ∈ t, (c i * ((f i - f a : ℝ) : ℂ) * Complex.I) * phaseC (r * (f i - f a)) = 0 := by
      have hd : HasDerivAt (fun x : ℝ => c a + ∑ i ∈ t, c i * phaseC (x * (f i - f a)))
          (0 + ∑ i ∈ t, c i * (((f i - f a : ℝ) : ℂ) * Complex.I * phaseC (r * (f i - f a)))) r :=
        (hasDerivAt_const r (c a)).add (HasDerivAt.fun_sum fun i _ => (hph_deriv (f i - f a) r).const_mul (c i))
      have hd0 : HasDerivAt (fun x : ℝ => c a + ∑ i ∈ t, c i * phaseC (x * (f i - f a))) 0 r := by
        simpa [hshift] using hasDerivAt_const r (0 : ℂ)
      have h0 := hd.unique hd0; rw [zero_add] at h0
      simpa only [mul_assoc] using h0
    have hinj' : Set.InjOn (fun i => f i - f a) t := fun x hx y hy hxy =>
      hinj (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) (sub_left_inj.mp hxy)
    have ht0 : ∀ i ∈ t, c i = 0 := fun i hi => by
      have hci := ih (fun i => c i * ((f i - f a : ℝ) : ℂ) * Complex.I) (fun i => f i - f a) hinj' hderiv i hi
      have hne : f i - f a ≠ 0 := sub_ne_zero.mpr fun heq => ha (hinj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a t) heq ▸ hi)
      have hneC : ((f i - f a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hci).resolve_right Complex.I_ne_zero)).resolve_right hneC
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · have h0 := hshift 0
      rw [Finset.sum_eq_zero fun j hj => by rw [ht0 j hj, zero_mul], add_zero] at h0; exact h0
    · exact ht0 i hit

private lemma phaseC_finset_eq_of_sum_eq (S T : Finset (Fin 6 → ℝ))
    (h : ∀ θ : Fin 6 → ℝ, ∑ u ∈ S, phaseC (u ⬝ᵥ θ) = ∑ v ∈ T, phaseC (v ⬝ᵥ θ)) : S = T := by
  let U := S ∪ T
  let P (d : Fin 6 → ℝ) : Polynomial ℝ := ∑ k : Fin 6, Polynomial.C (d k) * Polynomial.X ^ (k : ℕ)
  have hP_ne (d : Fin 6 → ℝ) (hd : d ≠ 0) : P d ≠ 0 := fun h0 => hd <| funext fun k => by
    have hk := congrArg (fun p : Polynomial ℝ => p.coeff (k : ℕ)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hk
    simpa [Fin.val_inj] using hk
  have hP_eval (d : Fin 6 → ℝ) (x : ℝ) : (P d).eval x = d ⬝ᵥ (fun k : Fin 6 => x ^ (k : ℕ)) := by
    simp [P, Polynomial.eval_finsetSum, dotProduct]
  let bad : Finset ℝ := ((U ×ˢ U).filter fun p => p.1 ≠ p.2).biUnion fun p => (P (p.1 - p.2)).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset bad
  let θ₀ : Fin 6 → ℝ := fun k => x ^ (k : ℕ)
  have hinj : Set.InjOn (fun u : Fin 6 → ℝ => u ⬝ᵥ θ₀) U := fun u hu v hv huv => by
    by_contra hne
    have hmem : (u, v) ∈ (U ×ˢ U).filter fun p => p.1 ≠ p.2 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hne⟩
    have huv' : u ⬝ᵥ (fun k : Fin 6 => x ^ (k : ℕ)) = v ⬝ᵥ (fun k : Fin 6 => x ^ (k : ℕ)) := huv
    have hroot : x ∈ (P (u - v)).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne _ (sub_ne_zero.mpr hne)), Polynomial.IsRoot.def, hP_eval, sub_dotProduct, huv', sub_self]
    exact hx (Finset.mem_biUnion.mpr ⟨(u, v), hmem, hroot⟩)
  let c (u : Fin 6 → ℝ) : ℂ := (if u ∈ S then 1 else 0) - (if u ∈ T then 1 else 0)
  have hsum0 (t : ℝ) : ∑ u ∈ U, c u * phaseC (t * (u ⬝ᵥ θ₀)) = 0 := by
    have h1 (A : Finset (Fin 6 → ℝ)) (hAU : A ⊆ U) :
        ∑ u ∈ U, (if u ∈ A then (1 : ℂ) else 0) * phaseC (t * (u ⬝ᵥ θ₀)) = ∑ u ∈ A, phaseC (u ⬝ᵥ (t • θ₀)) := by
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU]
      refine Finset.sum_congr rfl fun u _ => by rw [dotProduct_smul, smul_eq_mul]
    simp_rw [c, sub_mul, Finset.sum_sub_distrib, h1 S Finset.subset_union_left, h1 T Finset.subset_union_right, h (t • θ₀), sub_self]
  have hc0 := phaseC_sum_eq_zero_imp U c (fun u => u ⬝ᵥ θ₀) hinj hsum0
  ext u; constructor <;> intro hu
  · have hcu := hc0 u (Finset.mem_union_left T hu); by_contra huT; simp [c, hu, huT] at hcu
  · have hcu := hc0 u (Finset.mem_union_right S hu); by_contra huS; simp [c, hu, huS] at hcu

private lemma e6_weights27_unimodular_basis :
    let v0 : Fin 6 → ℤ := ![1, 0, 0, 0, 0, 0]
    let v1 : Fin 6 → ℤ := ![0, 1, -1, 0, 0, 0]
    let v2 : Fin 6 → ℤ := ![-1, 0, 1, 0, 0, 0]
    let v3 : Fin 6 → ℤ := ![-1, 0, 0, 1, -1, 0]
    let v4 : Fin 6 → ℤ := ![-1, 0, 0, 0, 1, -1]
    let v5 : Fin 6 → ℤ := ![-1, 0, 0, 0, 0, 1]
    (v0 ∈ e6Weights27 ∧ v1 ∈ e6Weights27 ∧ v2 ∈ e6Weights27 ∧ v3 ∈ e6Weights27 ∧ v4 ∈ e6Weights27 ∧ v5 ∈ e6Weights27) ∧
    (Pi.single 0 1 = v0 ∧ Pi.single 1 1 = v1 + v2 + v0 ∧ Pi.single 2 1 = v2 + v0 ∧
     Pi.single 3 1 = v3 + v4 + v5 + (3 : ℤ) • v0 ∧ Pi.single 4 1 = v4 + v5 + (2 : ℤ) • v0 ∧ Pi.single 5 1 = v5 + v0) := by
  exact ⟨⟨List.mem_toFinset.mpr (by decide), List.mem_toFinset.mpr (by decide), List.mem_toFinset.mpr (by decide),
    List.mem_toFinset.mpr (by decide), List.mem_toFinset.mpr (by decide), List.mem_toFinset.mpr (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- **Normalizer-to-Weyl Theorem (`N_{CompactE6}(t₆) → W(E₆)`):** every `g ∈ CompactE6`
preserving the Cartan subalgebra `e6OfCartan` acts on it via a concrete Weyl element `w : E6Weyl`. -/
theorem e6_normalizer_induces_weyl (g : CompactE6)
    (hnorm : ∀ φ : Fin 6 → ℝ, ∃ φ' : Fin 6 → ℝ, e6Ad g (e6OfCartan φ) = e6OfCartan φ') :
    ∃ w : E6Weyl, ∀ φ : Fin 6 → ℝ, e6Ad g (e6OfCartan φ) = e6OfCartan (e6WeylCartanAct w φ) := by
  have hC_ext (φ : Fin 6 → ℝ) (k : Fin 6) : e6CoordEquiv (e6OfCartan φ) (e6Idx78 (Sum.inl k)) = φ k := by
    rw [e6CoordEquiv_ofCartan]; simp [e6CartanEmbed]
  let L : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun φ k => e6CoordEquiv (e6Ad g (e6OfCartan φ)) (e6Idx78 (Sum.inl k))
      map_add' := fun a b => funext fun k => by
        have h : e6OfCartan (a + b) = e6OfCartan a + e6OfCartan b := e6CoordEquiv.injective <| by
          rw [map_add, e6CoordEquiv_ofCartan, e6CoordEquiv_ofCartan, e6CoordEquiv_ofCartan]
          funext idx; rcases he : e6Idx78.symm idx with i | i | i | i | p <;> simp [e6CartanEmbed, he]
        rw [h, show e6Ad g (e6OfCartan a + e6OfCartan b) = e6Ad g (e6OfCartan a) + e6Ad g (e6OfCartan b) from
          Subtype.ext (by simp [e6Ad, Matrix.mul_add, Matrix.add_mul]), map_add]; rfl
      map_smul' := fun r a => funext fun k => by
        have h : e6OfCartan (r • a) = r • e6OfCartan a := e6CoordEquiv.injective <| by
          rw [map_smul, e6CoordEquiv_ofCartan, e6CoordEquiv_ofCartan]
          funext idx; rcases he : e6Idx78.symm idx with i | i | i | i | p <;> simp [e6CartanEmbed, he]
        rw [h, show e6Ad g (r • e6OfCartan a) = r • e6Ad g (e6OfCartan a) from Subtype.ext (by simp [e6Ad]), map_smul]; rfl }
  have hL_eq (φ : Fin 6 → ℝ) : e6Ad g (e6OfCartan φ) = e6OfCartan (L φ) := by
    obtain ⟨φ', hφ'⟩ := hnorm φ
    have h1 : L φ = φ' := funext fun k => by change e6CoordEquiv (e6Ad g (e6OfCartan φ)) _ = _; rw [hφ', hC_ext]
    rwa [h1]
  have hL_dot (φ ψ : Fin 6 → ℝ) : dotProduct (L φ) (L ψ) = dotProduct φ ψ := by
    rw [← e6Inner_ofCartan, ← e6Inner_ofCartan, ← hL_eq, ← hL_eq]; exact e6Inner_conj g _ _
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp fun a b hab => by
    have h0 : dotProduct (a - b) (a - b) = 0 := by rw [← hL_dot, map_sub, hab, sub_self, dotProduct_zero]
    funext i
    exact sub_eq_zero.mp (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0 i (Finset.mem_univ i)))
  have hAng_add (a b : Fin 6 → ℝ) : e6CartanToAngle (a + b) = e6CartanToAngle a + e6CartanToAngle b := funext fun k => by
    fin_cases k <;> (simp [e6CartanToAngle, e6VToAngle, e6TorusToAngle, f4SO8ToTorus, e6CartanToV]; ring)
  have hAng_smul (r : ℝ) (a : Fin 6 → ℝ) : e6CartanToAngle (r • a) = r • e6CartanToAngle a := funext fun k => by
    fin_cases k <;> (simp [e6CartanToAngle, e6VToAngle, e6TorusToAngle, f4SO8ToTorus, e6CartanToV]; ring)
  have hCar_add (a b : Fin 6 → ℝ) : e6AngleToCartan (a + b) = e6AngleToCartan a + e6AngleToCartan b := funext fun k => by
    fin_cases k <;> (simp [e6AngleToCartan, e6VToCartan, e6AngleToV]; ring)
  have hCar_smul (r : ℝ) (a : Fin 6 → ℝ) : e6AngleToCartan (r • a) = r • e6AngleToCartan a := funext fun k => by
    fin_cases k <;> (simp [e6AngleToCartan, e6VToCartan, e6AngleToV]; ring)
  let M : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => e6CartanToAngle (L (e6AngleToCartan (Pi.single j 1))) i
  have hM_mul (θ : Fin 6 → ℝ) : e6CartanToAngle (L (e6AngleToCartan θ)) = M *ᵥ θ := by
    let F : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
      { toFun := fun η => e6CartanToAngle (L (e6AngleToCartan η))
        map_add' := fun a b => by rw [hCar_add, map_add, hAng_add]
        map_smul' := fun r a => by rw [hCar_smul, map_smul, hAng_smul]; rfl }
    have hθ : θ = ∑ j : Fin 6, θ j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
    change F θ = M *ᵥ θ; conv_lhs => rw [hθ, map_sum]
    simp_rw [map_smul]; funext i; simp [M, F, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hM_cartan : Mᵀ * e6CartanR * M = e6CartanR := by
    ext i j
    have hdot (θ η : Fin 6 → ℝ) : (M *ᵥ θ) ⬝ᵥ (e6CartanR *ᵥ (M *ᵥ η)) = θ ⬝ᵥ (e6CartanR *ᵥ η) := by
      have hd := hL_dot (e6AngleToCartan θ) (e6AngleToCartan η)
      rw [e6Dot_eq_angle_dot_simple (L (e6AngleToCartan θ)), e6Dot_eq_angle_dot_simple (e6AngleToCartan θ),
        e6SimpleRootPair, e6SimpleRootPair, e6CartanToAngle_e6AngleToCartan, e6CartanToAngle_e6AngleToCartan,
        hM_mul, hM_mul] at hd; exact hd
    have hij := hdot (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec] at hij
    simpa [Matrix.mulVec_single, dotProduct_single] using hij
  have hM_gram : M * e6GramR * Mᵀ = e6GramR := by
    let A : Matrix (Fin 6) (Fin 6) ℝ := (1 / 3 : ℝ) • (e6GramR * Mᵀ * e6CartanR)
    have hAM : A * M = 1 := by
      have h1 : e6GramR * Mᵀ * e6CartanR * M = e6GramR * e6CartanR := by
        calc e6GramR * Mᵀ * e6CartanR * M = e6GramR * (Mᵀ * e6CartanR * M) := by simp only [Matrix.mul_assoc]
          _ = e6GramR * e6CartanR := by rw [hM_cartan]
      dsimp only [A]; rw [Matrix.smul_mul, h1, e6GramR_mul_e6CartanR, smul_smul]; norm_num
    have hM_surj : Function.Surjective (M *ᵥ ·) := fun θ => by
      obtain ⟨φ, hφ⟩ := hL_surj (e6AngleToCartan θ)
      refine ⟨e6CartanToAngle φ, ?_⟩
      dsimp only; rw [← hM_mul, e6AngleToCartan_e6CartanToAngle, hφ, e6CartanToAngle_e6AngleToCartan]
    have hMA : M * A = 1 := Matrix.ext_of_mulVec_single fun j => by
      obtain ⟨v, hv⟩ := hM_surj (Pi.single j 1)
      dsimp only at hv
      rw [Matrix.one_mulVec, ← hv, Matrix.mulVec_mulVec, Matrix.mul_assoc, hAM, Matrix.mul_one]
    have h1 := congrArg (· * e6GramR) hMA; rw [Matrix.one_mul] at h1
    have h2 : M * A * e6GramR = M * e6GramR * Mᵀ := by
      dsimp only [A]
      calc M * ((1 / 3 : ℝ) • (e6GramR * Mᵀ * e6CartanR)) * e6GramR
          = (1 / 3 : ℝ) • (M * e6GramR * Mᵀ * (e6CartanR * e6GramR)) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = (1 / 3 : ℝ) • ((3 : ℝ) • (M * e6GramR * Mᵀ)) := by rw [e6CartanR_mul_e6GramR, Matrix.mul_smul, Matrix.mul_one]
        _ = M * e6GramR * Mᵀ := by rw [smul_smul]; norm_num
    exact h2.symm.trans h1
  have hchar (θ : Fin 6 → ℝ) : e6Char27 (M *ᵥ θ) = e6Char27 θ := by
    have hconj : g * e6TorusAngle θ * g⁻¹ = e6TorusAngle (M *ᵥ θ) := by
      have h1 := e6Exp_conj g (e6OfCartan (e6AngleToCartan θ)) 1
      rw [hL_eq, e6Exp_ofCartan_one_eq_torusAngle, e6Exp_ofCartan_one_eq_torusAngle,
        e6CartanToAngle_e6AngleToCartan, hM_mul] at h1; exact h1
    have htr : (g * e6TorusAngle θ * g⁻¹).1.1.trace = (e6TorusAngle θ).1.1.trace := by
      change (g.1.1 * (e6TorusAngle θ).1.1 * (g.1⁻¹).1).trace = _
      rw [unit_inv_val g.1, Matrix.trace_mul_cycle, unit_h_mul g.1, Matrix.one_mul]
    rw [← e6Torus_angle_trace_eq_e6Char27 (M *ᵥ θ), ← e6Torus_angle_trace_eq_e6Char27 θ]
    change (e6TorusAngle (M *ᵥ θ)).1.1.trace = (e6TorusAngle θ).1.1.trace; rw [← hconj, htr]
  have hM_inj : Function.Injective (Mᵀ *ᵥ ·) := fun u v huv => by
    have h1 : ((1 / 3 : ℝ) • (e6CartanR * M * e6GramR)) *ᵥ (Mᵀ *ᵥ u) = ((1 / 3 : ℝ) • (e6CartanR * M * e6GramR)) *ᵥ (Mᵀ *ᵥ v) :=
      congrArg _ huv
    have hL1 : ((1 / 3 : ℝ) • (e6CartanR * M * e6GramR)) * Mᵀ = 1 := by
      calc ((1 / 3 : ℝ) • (e6CartanR * M * e6GramR)) * Mᵀ
          = (1 / 3 : ℝ) • (e6CartanR * (M * e6GramR * Mᵀ)) := by rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = (1 / 3 : ℝ) • (e6CartanR * e6GramR) := by rw [hM_gram]
        _ = 1 := by rw [e6CartanR_mul_e6GramR, smul_smul]; norm_num
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL1, Matrix.one_mulVec, Matrix.one_mulVec] at h1; exact h1
  have hwt_map : ∀ μ ∈ e6Weights27, ∃ ν ∈ e6Weights27, Mᵀ *ᵥ (fun i => (μ i : ℝ)) = fun i => (ν i : ℝ) := by
    let castR : (Fin 6 → ℤ) → (Fin 6 → ℝ) := fun μ i => (μ i : ℝ)
    have hcast_inj : Function.Injective castR := fun a b hab => funext fun i => Int.cast_injective (congrFun hab i)
    let S : Finset (Fin 6 → ℝ) := e6Weights27.image (fun μ => Mᵀ *ᵥ castR μ)
    let T : Finset (Fin 6 → ℝ) := e6Weights27.image castR
    have hST : S = T := phaseC_finset_eq_of_sum_eq S T fun θ => by
      have htor (μ : Fin 6 → ℤ) (η : Fin 6 → ℝ) : torusChar 6 μ η = phaseC (castR μ ⬝ᵥ η) := by
        simp only [torusChar, phaseC, castR, dotProduct, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hS : ∑ u ∈ S, phaseC (u ⬝ᵥ θ) = e6Char27 (M *ᵥ θ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hcast_inj (hM_inj hab)), e6Char27]
        refine Finset.sum_congr rfl fun μ _ => by
          dsimp only; rw [htor, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      have hT : ∑ v ∈ T, phaseC (v ⬝ᵥ θ) = e6Char27 θ := by
        rw [Finset.sum_image (fun a _ b _ hab => hcast_inj hab), e6Char27]
        exact Finset.sum_congr rfl fun μ _ => (htor μ θ).symm
      rw [hS, hT, hchar θ]
    intro μ hμ
    have hmem : Mᵀ *ᵥ castR μ ∈ T := hST ▸ Finset.mem_image_of_mem _ hμ
    obtain ⟨ν, hν, hνeq⟩ := Finset.mem_image.mp hmem; exact ⟨ν, hν, hνeq.symm⟩
  obtain ⟨⟨h0m, h1m, h2m, h3m, h4m, h5m⟩, ⟨he0, he1, he2, he3, he4, he5⟩⟩ := e6_weights27_unimodular_basis
  obtain ⟨w0, hw0m, hw0⟩ := hwt_map _ h0m; obtain ⟨w1, hw1m, hw1⟩ := hwt_map _ h1m
  obtain ⟨w2, hw2m, hw2⟩ := hwt_map _ h2m; obtain ⟨w3, hw3m, hw3⟩ := hwt_map _ h3m
  obtain ⟨w4, hw4m, hw4⟩ := hwt_map _ h4m; obtain ⟨w5, hw5m, hw5⟩ := hwt_map _ h5m
  let Wcol : Fin 6 → (Fin 6 → ℤ) := ![w0, w1 + w2 + w0, w2 + w0, w3 + w4 + w5 + (3 : ℤ) • w0, w4 + w5 + (2 : ℤ) • w0, w5 + w0]
  let Winv : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j => Wcol j i
  have hWinv_eq : Winv.map (Int.cast : ℤ → ℝ) = Mᵀ := by
    have hcol (j : Fin 6) : Mᵀ *ᵥ (fun i => ((Pi.single j (1 : ℤ) : Fin 6 → ℤ) i : ℝ)) = fun i => (Wcol j i : ℝ) := by
      have hadd (a b : Fin 6 → ℤ) : (fun i => ((a + b) i : ℝ)) = (fun i => (a i : ℝ)) + (fun i => (b i : ℝ)) := funext fun i => by simp
      have hsm (k : ℤ) (a : Fin 6 → ℤ) : (fun i => ((k • a) i : ℝ)) = (k : ℝ) • (fun i => (a i : ℝ)) := funext fun i => by simp
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [he0]; simpa [Wcol] using hw0
      · rw [he1, hadd, hadd, Matrix.mulVec_add, Matrix.mulVec_add, hw1, hw2, hw0]; funext i; simp [Wcol]
      · rw [he2, hadd, Matrix.mulVec_add, hw2, hw0]; funext i; simp [Wcol]
      · rw [he3, hadd, hadd, hadd, hsm, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
          hw3, hw4, hw5, hw0]; funext i; simp [Wcol]
      · rw [he4, hadd, hadd, hsm, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hw4, hw5, hw0]; funext i; simp [Wcol]
      · rw [he5, hadd, Matrix.mulVec_add, hw5, hw0]; funext i; simp [Wcol]
    ext i j
    have hj := congrFun (hcol j) i
    have hsingle : (fun r => ((Pi.single j (1 : ℤ) : Fin 6 → ℤ) r : ℝ)) = Pi.single j (1 : ℝ) := funext fun r => by
      by_cases h : r = j <;> simp [h]
    rw [hsingle] at hj
    have hmt : (Mᵀ *ᵥ Pi.single j (1 : ℝ)) i = Mᵀ i j := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmt] at hj; simpa [Winv, Matrix.map_apply] using hj.symm
  have hWinv_orth : Winvᵀ * e6Gram * Winv = e6Gram := by
    ext i j
    have hM_eq : (Winv.map (Int.cast : ℤ → ℝ))ᵀ = M := by rw [hWinv_eq, Matrix.transpose_transpose]
    have hgram' : (Winv.map (Int.cast : ℤ → ℝ))ᵀ * e6GramR * Winv.map (Int.cast : ℤ → ℝ) = e6GramR := by
      rw [hM_eq, hWinv_eq]; exact hM_gram
    have hij := congrFun (congrFun hgram' i) j
    exact Int.cast_injective (α := ℝ) (by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
      simpa [e6GramR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] using hij)
  have hWinv_center (j : Fin 6) : e6CenterCharge (fun i => Winv i j) = e6CenterCharge (Pi.single j 1) := by
    have hz0 := (e6Weights27_props _ hw0m).2; have hz1 := (e6Weights27_props _ hw1m).2; have hz2 := (e6Weights27_props _ hw2m).2
    have hz3 := (e6Weights27_props _ hw3m).2; have hz4 := (e6Weights27_props _ hw4m).2; have hz5 := (e6Weights27_props _ hw5m).2
    have h0 := (e6Weights27_props _ h0m).2; have h1 := (e6Weights27_props _ h1m).2; have h2 := (e6Weights27_props _ h2m).2
    have h3 := (e6Weights27_props _ h3m).2; have h4 := (e6Weights27_props _ h4m).2; have h5 := (e6Weights27_props _ h5m).2
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [he0]; change e6CenterCharge w0 = _; rw [hz0, h0]
    · rw [he1]; change e6CenterCharge (w1 + w2 + w0) = _; simp only [map_add, hz1, hz2, hz0, h1, h2, h0]
    · rw [he2]; change e6CenterCharge (w2 + w0) = _; simp only [map_add, hz2, hz0, h2, h0]
    · rw [he3]; change e6CenterCharge (w3 + w4 + w5 + (3 : ℤ) • w0) = _; simp only [map_add, map_zsmul, hz3, hz4, hz5, hz0, h3, h4, h5, h0]
    · rw [he4]; change e6CenterCharge (w4 + w5 + (2 : ℤ) • w0) = _; simp only [map_add, map_zsmul, hz4, hz5, hz0, h4, h5, h0]
    · rw [he5]; change e6CenterCharge (w5 + w0) = _; simp only [map_add, hz5, hz0, h5, h0]
  let u : E6Weyl := ⟨Winv, hWinv_orth, hWinv_center⟩
  refine ⟨u⁻¹, fun φ => ?_⟩
  rw [hL_eq φ]; congr 1
  have hM_eq : (u.valᵀ.map (Int.cast : ℤ → ℝ)) = M := by
    have h1 : (Winv.map (Int.cast : ℤ → ℝ))ᵀ = M := by rw [hWinv_eq, Matrix.transpose_transpose]
    rw [← h1]; ext i j; rfl
  rw [e6WeylCartanAct, e6WeylAngleAct, inv_inv, hM_eq, ← hM_mul, e6AngleToCartan_e6CartanToAngle, e6AngleToCartan_e6CartanToAngle]

/-! ### 2. Exact Cartan Orbit Classification, Unconditional Dominant Uniqueness & Master Theorem -/

private lemma e6Bracket_ofCartan_ofCartan (φ ψ : Fin 6 → ℝ) : e6Bracket (e6OfCartan φ) (e6OfCartan ψ) = 0 := by
  apply e6CoordEquiv.injective; rw [map_zero]
  rw [← e6CoordEquiv.symm_apply_apply (e6OfCartan φ), ← e6CoordEquiv.symm_apply_apply (e6OfCartan ψ)]
  change e6Bracket78 (e6CoordEquiv (e6OfCartan φ)) (e6CoordEquiv (e6OfCartan ψ)) = 0
  rw [e6Bracket78_ofCartan, e6CoordEquiv_ofCartan]; funext idx
  rcases he : e6Idx78.symm idx with k | k | k | k | ⟨j, k, l, m⟩ <;>
    (simp [e6CartanAdVec, e6CartanEmbed, e6CoordU1, e6CoordU2, e6CoordU3, he]; try (fin_cases k <;> simp))

private lemma e6AdO78_e6Exp_fix_of_bracket_zero {Z Y : E6LieAlg} (h0 : e6Bracket Z Y = 0) (t : ℝ) :
    (e6AdO78 (e6Exp Z t)).1 *ᵥ e6CoordEquiv Y = e6CoordEquiv Y := by
  rw [e6AdO78_e6Exp_eq_exp_ad]
  let A := adCLMOf e6Bracket78 e6Bracket78_add_right e6Bracket78_smul_right (e6CoordEquiv Z)
  have hAv : A (e6CoordEquiv Y) = 0 := by
    simp only [A, adCLMOf_apply, e6Bracket78, e6CoordEquiv.symm_apply_apply, h0, map_zero]
  have hcomm (s : ℝ) : NormedSpace.exp (s • A) * A = A * NormedSpace.exp (s • A) :=
    (Commute.exp_left (show Commute (s • A) A by ext w; simp)).eq
  have hneg (s : ℝ) : HasDerivAt (fun r => NormedSpace.exp ((-r) • A)) (-(NormedSpace.exp ((-s) • A) * A)) s :=
    ((hasDerivAt_exp_smul_const' A (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [← hcomm (-s), neg_one_smul])
  let F (s : ℝ) : Fin 78 → ℝ := NormedSpace.exp ((-s) • A) (e6CoordEquiv Y)
  have hF (s : ℝ) : HasDerivAt F 0 s :=
    ((ContinuousLinearMap.apply ℝ (Fin 78 → ℝ) (e6CoordEquiv Y)).hasFDerivAt.comp_hasDerivAt s (hneg s)).congr_deriv
      (by change -(NormedSpace.exp ((-s) • A) (A (e6CoordEquiv Y))) = 0; rw [hAv, map_zero, neg_zero])
  have hconst := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
  rw [show F 0 = e6CoordEquiv Y by simp [F, show (0 : ℝ) • A = 0 by ext w; simp, NormedSpace.exp_zero]] at hconst
  have hinv_exp : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    let G (u : ℝ) : (Fin 78 → ℝ) →L[ℝ] (Fin 78 → ℝ) := NormedSpace.exp (u • A) * NormedSpace.exp ((-u) • A)
    have hG (u : ℝ) : HasDerivAt G 0 u :=
      (((hasDerivAt_exp_smul_const' A u).congr_deriv (hcomm u).symm).mul (hneg u)).congr_deriv
        (by rw [mul_assoc, ← mul_add, ← hcomm (-u), add_neg_cancel, mul_zero])
    simpa [G, show (0 : ℝ) • A = 0 by ext w; simp, NormedSpace.exp_zero] using
      is_const_of_deriv_eq_zero (fun u => (hG u).differentiableAt) (fun u => (hG u).deriv) t 0
  have h1 := congrArg (fun u => NormedSpace.exp (t • A) u) hconst
  rw [show NormedSpace.exp (t • A) (F t) = e6CoordEquiv Y by
    change (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) _ = _; rw [hinv_exp]; rfl] at h1
  exact h1.symm

/-- **Exact Cartan Orbit Classification (`CompactE6` vs `W(E₆)`):** two arbitrary Cartan vectors
`φ₁, φ₂ ∈ ℝ⁶` (regular or singular) are `CompactE6`-conjugate iff they lie in the same `W(E₆)`-orbit. -/
theorem e6_conj_cartan_iff_weyl (φ₁ φ₂ : Fin 6 → ℝ) :
    (∃ g : CompactE6, e6Ad g (e6OfCartan φ₁) = e6OfCartan φ₂) ↔
      (∃ w : E6Weyl, e6WeylCartanAct w φ₁ = φ₂) := by
  constructor
  · rintro ⟨g, hg⟩
    let v₂ : Fin 78 → ℝ := e6CoordEquiv (e6OfCartan φ₂)
    let K : Subgroup (Matrix.orthogonalGroup (Fin 78) ℝ) :=
      { carrier := { h | h ∈ e6AdO78.range ∧ h.1 *ᵥ v₂ = v₂ }
        one_mem' := ⟨e6AdO78.range.one_mem, Matrix.one_mulVec _⟩
        mul_mem' := fun {a b} ha hb => ⟨e6AdO78.range.mul_mem ha.1 hb.1, by
          change (a.1 * b.1) *ᵥ v₂ = v₂; rw [← Matrix.mulVec_mulVec, hb.2, ha.2]⟩
        inv_mem' := fun {a} ha => ⟨e6AdO78.range.inv_mem ha.1, by
          have ha' : a.1ᵀ * a.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using a.2.1
          change a.1ᵀ *ᵥ v₂ = v₂; conv_lhs => rw [← ha.2]
          rw [Matrix.mulVec_mulVec, ha', Matrix.one_mulVec]⟩ }
    have hK_compact : IsCompact (K : Set (Matrix.orthogonalGroup (Fin 78) ℝ)) := by
      have hcont : Continuous (fun h : Matrix.orthogonalGroup (Fin 78) ℝ => h.1 *ᵥ v₂) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ =>
          Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)) continuous_const
      exact isCompact_range_e6AdO78.inter_right (isClosed_eq hcont continuous_const)
    let P : (Fin 78 → ℝ) → Prop := fun u => e6Bracket78 u v₂ = 0
    have hP_br (x y : Fin 78 → ℝ) (hx : P x) (hy : P y) : P (e6Bracket78 x y) := by
      have hX : e6Bracket (e6CoordEquiv.symm x) (e6OfCartan φ₂) = 0 := e6CoordEquiv.injective (by simpa [P, e6Bracket78, v₂] using hx)
      have hY : e6Bracket (e6CoordEquiv.symm y) (e6OfCartan φ₂) = 0 := e6CoordEquiv.injective (by simpa [P, e6Bracket78, v₂] using hy)
      have hXY : e6Bracket (e6Bracket (e6CoordEquiv.symm x) (e6CoordEquiv.symm y)) (e6OfCartan φ₂) = 0 := Subtype.ext <| by
        have hXv := congrArg Subtype.val hX; have hYv := congrArg Subtype.val hY
        simp only [e6Bracket, Submodule.coe_zero] at hXv hYv ⊢
        have hX' : (e6CoordEquiv.symm x).1 * (e6OfCartan φ₂).1 = (e6OfCartan φ₂).1 * (e6CoordEquiv.symm x).1 := sub_eq_zero.mp hXv
        have hY' : (e6CoordEquiv.symm y).1 * (e6OfCartan φ₂).1 = (e6OfCartan φ₂).1 * (e6CoordEquiv.symm y).1 := sub_eq_zero.mp hYv
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hX', hY']
        rw [← Matrix.mul_assoc (e6CoordEquiv.symm x).1, hX', Matrix.mul_assoc, ← Matrix.mul_assoc (e6CoordEquiv.symm y).1, hY', Matrix.mul_assoc]; abel
      simpa [P, e6Bracket78, v₂] using congrArg e6CoordEquiv hXY
    have hK_pres (h : Matrix.orthogonalGroup (Fin 78) ℝ) (hh : h ∈ K) (x : Fin 78 → ℝ) (hx : P x) : P (h.1 *ᵥ x) := by
      obtain ⟨k, rfl⟩ := hh.1
      have hkv : e6Ad k (e6OfCartan φ₂) = e6OfCartan φ₂ := e6CoordEquiv.injective <| by
        have h2 := hh.2; change e6AdMat78 k *ᵥ v₂ = v₂ at h2; rwa [e6AdMat78_mulVec, e6CoordEquiv.symm_apply_apply] at h2
      have hkx : (e6AdO78 k).1 *ᵥ x = e6CoordEquiv (e6Ad k (e6CoordEquiv.symm x)) := by
        change e6AdMat78 k *ᵥ x = _; exact e6AdMat78_mulVec k x
      have hx' : e6Bracket (e6CoordEquiv.symm x) (e6OfCartan φ₂) = 0 := e6CoordEquiv.injective (by simpa [P, e6Bracket78, v₂] using hx)
      have hbr : e6Bracket (e6Ad k (e6CoordEquiv.symm x)) (e6OfCartan φ₂) = 0 := by
        rw [← hkv, ← e6Ad_bracket, hx']; exact Subtype.ext (by simp [e6Ad])
      dsimp only [P]
      rw [hkx, e6Bracket78, e6CoordEquiv.symm_apply_apply, show e6CoordEquiv.symm v₂ = e6OfCartan φ₂ from e6CoordEquiv.symm_apply_apply _, hbr, map_zero]
    have hK_exp (z : Fin 78 → ℝ) (hz : P z) (t : ℝ) : ∃ h ∈ K,
        ∀ v, h.1 *ᵥ v = NormedSpace.exp (t • adCLMOf e6Bracket78 e6Bracket78_add_right e6Bracket78_smul_right z) v := by
      have hz' : e6Bracket (e6CoordEquiv.symm z) (e6OfCartan φ₂) = 0 := e6CoordEquiv.injective (by simpa [P, e6Bracket78, v₂] using hz)
      refine ⟨e6AdO78 (e6Exp (e6CoordEquiv.symm z) t), ⟨⟨_, rfl⟩, e6AdO78_e6Exp_fix_of_bracket_zero hz' t⟩, fun v => ?_⟩
      simpa [e6CoordEquiv.apply_symm_apply] using e6AdO78_e6Exp_eq_exp_ad (e6CoordEquiv.symm z) t v
    let Z : Fin 78 → ℝ := e6CoordEquiv (e6Ad g e6RegCartan)
    have hPZ : P Z := by
      have hbr : e6Bracket (e6Ad g e6RegCartan) (e6OfCartan φ₂) = 0 := by
        rw [← hg, ← e6Ad_bracket, e6RegCartan, e6Bracket_ofCartan_ofCartan]; exact Subtype.ext (by simp [e6Ad])
      simpa [P, Z, e6Bracket78, v₂] using congrArg e6CoordEquiv hbr
    have hPreg : P (e6CoordEquiv e6RegCartan) := by
      simpa [P, e6Bracket78, v₂, e6RegCartan] using congrArg e6CoordEquiv (e6Bracket_ofCartan_ofCartan e6RhoVec φ₂)
    obtain ⟨hk, hkK, _, hcomm⟩ := hunt_variational_subalgebra e6Bracket78 e6Bracket78_add_right e6Bracket78_smul_right
      e6Bracket78_skew e6Bracket78_ad_skew K hK_compact P hP_br hK_pres hK_exp Z (e6CoordEquiv e6RegCartan) hPZ hPreg
    obtain ⟨k, rfl⟩ := hkK.1
    have hk_fix : e6Ad k (e6OfCartan φ₂) = e6OfCartan φ₂ := e6CoordEquiv.injective <| by
      have h2 := hkK.2; change e6AdMat78 k *ᵥ v₂ = v₂ at h2; rwa [e6AdMat78_mulVec, e6CoordEquiv.symm_apply_apply] at h2
    have hkz : (e6AdO78 k).1 *ᵥ Z = e6CoordEquiv (e6Ad (k * g) e6RegCartan) := by
      change e6AdMat78 k *ᵥ Z = _; rw [e6AdMat78_mulVec, e6CoordEquiv.symm_apply_apply, e6Ad_mul]
    rw [hkz] at hcomm
    have hbr_reg : e6Bracket (e6Ad (k * g) e6RegCartan) e6RegCartan = 0 := e6CoordEquiv.injective <| by
      rw [map_zero]; simpa [e6Bracket78, e6CoordEquiv.symm_apply_apply] using hcomm
    obtain ⟨ψ, hψ⟩ := (e6_bracket_reg_eq_zero_iff _).mp hbr_reg
    let g' : CompactE6 := k * g
    have hg'_φ : e6Ad g' (e6OfCartan φ₁) = e6OfCartan φ₂ := by rw [e6Ad_mul, hg, hk_fix]
    have hginv_norm (φ : Fin 6 → ℝ) : ∃ φ' : Fin 6 → ℝ, e6Ad g'⁻¹ (e6OfCartan φ) = e6OfCartan φ' := by
      apply (e6_bracket_reg_eq_zero_iff _).mp
      have h1 : e6Ad g'⁻¹ (e6OfCartan ψ) = e6RegCartan := by rw [← hψ, ← e6Ad_mul, inv_mul_cancel]; exact Subtype.ext (by simp [e6Ad])
      rw [← h1, ← e6Ad_bracket, e6Bracket_ofCartan_ofCartan]; exact Subtype.ext (by simp [e6Ad])
    obtain ⟨w', hw'⟩ := e6_normalizer_induces_weyl g'⁻¹ hginv_norm
    refine ⟨w'⁻¹, ?_⟩
    have hact := hw' φ₂; rw [← hg'_φ, ← e6Ad_mul, inv_mul_cancel] at hact
    have h1 : e6OfCartan φ₁ = e6OfCartan (e6WeylCartanAct w' φ₂) := (Subtype.ext (by simp [e6Ad])).symm.trans hact
    have hφ1 : φ₁ = e6WeylCartanAct w' φ₂ := funext fun i => by
      have h := congrFun (congrArg e6CoordEquiv h1) (e6Idx78 (Sum.inl i))
      simpa [e6CoordEquiv_ofCartan, e6CartanEmbed] using h
    rw [hφ1, ← e6WeylCartanAct_mul, inv_mul_cancel, e6WeylCartanAct_one]
  · rintro ⟨w, rfl⟩; obtain ⟨g, hg⟩ := compactE6_realizes_all_weyl_cartan w; exact ⟨g, hg φ₁⟩

/-- **Unconditional Dominant Weyl-Chamber Uniqueness (`E₆`):**
if two closed dominant Cartan vectors are `CompactE6`-conjugate (regular or singular), they are equal. -/
theorem e6_dominant_cartan_unique_of_conj {φ₁ φ₂ : Fin 6 → ℝ}
    (h₁ : IsDominantE6Cartan φ₁) (h₂ : IsDominantE6Cartan φ₂)
    (g : CompactE6) (hg : e6Ad g (e6OfCartan φ₁) = e6OfCartan φ₂) : φ₁ = φ₂ := by
  obtain ⟨w, hw⟩ := (e6_conj_cartan_iff_weyl φ₁ φ₂).mp ⟨g, hg⟩
  exact e6_weyl_dominant_unique h₁ h₂ hw

/-- **Exact Closed Dominant Weyl-Chamber Existence and Uniqueness (`E₆`):**
every `X ∈ E6LieAlg` is `CompactE6`-conjugate to a unique vector in the closed dominant chamber. -/
theorem e6_exists_unique_dominant_cartan (X : E6LieAlg) :
    ∃! φ : Fin 6 → ℝ, IsDominantE6Cartan φ ∧ ∃ g : CompactE6, e6Ad g X = e6OfCartan φ := by
  obtain ⟨g, φ, hg, hdom⟩ := e6_exists_conj_dominant_cartan X
  refine ⟨φ, ⟨hdom, g, hg⟩, ?_⟩
  rintro φ' ⟨hdom', g', hg'⟩
  have hconj : e6Ad (g * g'⁻¹) (e6OfCartan φ') = e6OfCartan φ := by
    rw [← hg', e6Ad_mul, ← e6Ad_mul g'⁻¹ g', inv_mul_cancel, show e6Ad 1 X = X from Subtype.ext (by simp [e6Ad]), hg]
  exact e6_dominant_cartan_unique_of_conj hdom' hdom (g * g'⁻¹) hconj

/-- **Master Theorem for Concrete Compact `E₆` Lie Algebra, Exponential, Cartan Conjugacy,
Unconditional Dominant Chamber Uniqueness, Orbit Classification, and Exact Killing Form (`2 h∨(E₆) = 24`):** -/
theorem compact_e6_cartan_conjugacy_master :
    Module.finrank ℝ E6LieAlg = 78 ∧
    (∀ Y : E6LieAlg, e6Bracket Y e6RegCartan = 0 ↔ ∃ φ : Fin 6 → ℝ, Y = e6OfCartan φ) ∧
    (∀ X : E6LieAlg, ∃! φ : Fin 6 → ℝ, IsDominantE6Cartan φ ∧ ∃ g : CompactE6, e6Ad g X = e6OfCartan φ) ∧
    (∀ (X : E6LieAlg) (t : ℝ), ∃ (g : CompactE6) (θ : Fin 6 → ℝ), g * e6Exp X t * g⁻¹ = e6TorusAngle θ) ∧
    (∀ φ₁ φ₂ : Fin 6 → ℝ, (∃ g : CompactE6, e6Ad g (e6OfCartan φ₁) = e6OfCartan φ₂) ↔
      ∃ w : E6Weyl, e6WeylCartanAct w φ₁ = φ₂) ∧
    (∀ f₁ f₂ : E6LieAlg → ℂ, (∀ g X, f₁ (e6Ad g X) = f₁ X) → (∀ g X, f₂ (e6Ad g X) = f₂ X) →
      (∀ φ : Fin 6 → ℝ, f₁ (e6OfCartan φ) = f₂ (e6OfCartan φ)) → f₁ = f₂) ∧
    (∀ X Y : E6LieAlg, (e6AdOpMat X * e6AdOpMat Y).trace = -24 * e6Inner X.1 Y.1 ∧
      (e6AdOpMat X * e6AdOpMat Y).trace = 4 * (X.1 * Y.1).trace.re) :=
  ⟨finrank_E6LieAlg, e6_bracket_reg_eq_zero_iff, e6_exists_unique_dominant_cartan, e6_exp_exists_conj_torus,
   e6_conj_cartan_iff_weyl, e6_chevalley_restriction_injective,
   fun X Y => ⟨e6_killing_form_eq_neg_24_inner X Y, e6_killing_form_eq_four_re_trace27 X Y⟩⟩

/-- Non-vacuity check: `e6RhoVec` is strictly dominant with exact Killing trace `-24 · ‖ρ‖² = -1872 < 0`. -/
example : IsStrictDominantE6Cartan e6RhoVec ∧
    (e6AdOpMat e6RegCartan * e6AdOpMat e6RegCartan).trace = -1872 := by
  refine ⟨fun k => by rw [e6RhoVec_dot_simple]; norm_num, ?_⟩
  rw [e6RegCartan, e6_killing_form_ofCartan_self, e6Dot_rho_eq_sum_angle, e6RhoVec,
    e6CartanToAngle_e6AngleToCartan]
  simp [Fin.sum_univ_six]; norm_num

end
end EverythingIsALie.CompactLie.E6Group
