/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.HuntCartanConjugacy
import EverythingIsALie.CompactLie.E8.WeylRealization

/-!
# Concrete `E₈` Cartan Conjugacy, Dominant Existence, Torus Conjugacy, Chevalley Restriction, and Killing Form

Builds directly on `HuntCartanConjugacy`, `CompactE8AdjointBase`, `CompactE8AdjointGroup`,
`CompactE8WeylGroup`, and `CompactE8WeylRealization` to prove:
1. Explicit regular Weyl-vector Cartan element `e8RegCartan = e8OfCartan e8RhoVec` with exact
   regularity `e8Bracket Y e8RegCartan = 0 ↔ ∃ φ, Y = e8OfCartan φ` and equivalence of simple-root
   and positive-root dominance on the closed dominant Weyl chamber `IsDominantE8Cartan`.
2. Full Lie-algebra Cartan conjugacy `e8_exists_conj_cartan`, closed dominant Weyl-chamber
   existence `e8_exists_conj_dominant_cartan`, and exponential maximal-torus conjugacy
   `e8_exp_exists_conj_torus`.
3. Chevalley restriction injectivity on `ℝ²⁴⁸` and `e8Exp(ℝ²⁴⁸)`, plus the exact dual-Coxeter
   Killing form `Tr(ad X · ad Y) = -60 · ⟨X, Y⟩` (`2 h∨(E₈) = 60`) verified from all `120` positive roots.
-/

namespace EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.Lie.SOEvenSpinorRepBridge
noncomputable section

/-! ### 1. Cartan Coordinates, Weyl Vector `e8RhoVec`, Dominance, and Exact Regularity -/

abbrev e8GramR : Matrix (Fin 8) (Fin 8) ℝ := CompactE8.e8Gram.map (Int.cast : ℤ → ℝ)
abbrev e8CartanR : Matrix (Fin 8) (Fin 8) ℝ := CompactE8.e8Cartan.map (Int.cast : ℤ → ℝ)

lemma e8CartanR_mul_e8GramR : e8CartanR * e8GramR = 1 := by
  ext i j
  have h := congrFun (congrFun CompactE8.e8Cartan_mul_e8Gram i) j
  simp only [e8CartanR, e8GramR, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at h ⊢
  exact_mod_cast h

lemma e8GramR_mul_e8CartanR : e8GramR * e8CartanR = 1 := by
  ext i j
  have h := congrFun (congrFun CompactE8.e8Gram_mul_e8Cartan i) j
  simp only [e8CartanR, e8GramR, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at h ⊢
  exact_mod_cast h

lemma e8GramR_symm (i j : Fin 8) : e8GramR i j = e8GramR j i := by
  have h : CompactE8.e8Gram i j = CompactE8.e8Gram j i := by fin_cases i <;> fin_cases j <;> decide
  simp only [e8GramR, Matrix.map_apply]
  exact_mod_cast h

/-- Simple-root pairings `k ↦ α_k · φ` of a Euclidean Cartan vector `φ : Fin 8 → ℝ`. -/
def e8SimpleRootPair (φ : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun k => dotProduct (halfVec ℝ (e8SimpleVec k)) φ

lemma e8CartanFromAngle_eq_gram_mulVec (φ : Fin 8 → ℝ) :
    e8CartanFromAngle φ = e8GramR *ᵥ e8SimpleRootPair φ := rfl

lemma e8SimpleRootPair_angleFromCartan (θ : Fin 8 → ℝ) :
    e8SimpleRootPair (e8AngleFromCartan θ) = e8CartanR *ᵥ θ := by
  have hdot (j m : Fin 8) :
      dotProduct (halfVec ℝ (e8SimpleVec j)) (halfVec ℝ (e8SimpleVec m)) = (CompactE8.e8Cartan j m : ℝ) := by
    have h := dot_halfVec_eq_int ℝ (e8SimpleVec_isE8Vec j) (e8SimpleVec_isE8Vec m)
    have h4 : dotZ (e8SimpleVec j) (e8SimpleVec m) / 4 = CompactE8.e8Cartan j m := by
      fin_cases j <;> fin_cases m <;> decide
    simpa [dotProduct, h4] using h
  funext k
  simp only [e8SimpleRootPair, e8AngleFromCartan, e8CartanR, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← hdot k m, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Right inverse of the angle–Cartan linear isomorphism `e8AngleFromCartan`. -/
theorem e8AngleFromCartan_right_inv (φ : Fin 8 → ℝ) :
    e8AngleFromCartan (e8CartanFromAngle φ) = φ := by
  let f : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := e8AngleFromCartan
      map_add' := e8AngleFromCartan_add
      map_smul' := fun c θ => funext fun i => by
        simp only [e8AngleFromCartan, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hf_inj : Function.Injective f := Function.LeftInverse.injective e8CartanFromAngle_left_inv
  have hf_surj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf_inj
  obtain ⟨θ, rfl⟩ := hf_surj φ
  change e8AngleFromCartan (e8CartanFromAngle (e8AngleFromCartan θ)) = e8AngleFromCartan θ
  rw [e8CartanFromAngle_left_inv]

lemma e8Root_dot_eq_sum_simple (α : E8Root) (φ : Fin 8 → ℝ) :
    dotProduct (halfVec ℝ α.1) φ = ∑ k : Fin 8, (e8CoordsZ α.1 k : ℝ) * e8SimpleRootPair φ k := by
  have hv : ∀ i : Fin 8, halfVec ℝ α.1 i = ∑ k : Fin 8, (e8CoordsZ α.1 k : ℝ) * halfVec ℝ (e8SimpleVec k) i := by
    intro i
    have hi := congrFun (e8_decomp_Z α.2.1) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [halfVec, hi, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [dotProduct, e8SimpleRootPair, hv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma e8Cartan_dot_eq_gram (φ ψ : Fin 8 → ℝ) :
    dotProduct φ ψ = e8SimpleRootPair φ ⬝ᵥ (e8GramR *ᵥ e8SimpleRootPair ψ) := by
  conv_lhs => rw [← e8AngleFromCartan_right_inv φ]
  simp only [e8AngleFromCartan, e8CartanFromAngle_eq_gram_mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∑ j : Fin 8, ∑ i : Fin 8, halfVec ℝ (e8SimpleVec j) i * (e8GramR *ᵥ e8SimpleRootPair φ) j * ψ i =
      (e8GramR *ᵥ e8SimpleRootPair φ) ⬝ᵥ e8SimpleRootPair ψ := by
    simp only [dotProduct, e8SimpleRootPair]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e8GramR_symm j i]; ring

lemma e8SimpleRootPair_injective : Function.Injective e8SimpleRootPair := fun φ₁ φ₂ h => by
  rw [← e8AngleFromCartan_right_inv φ₁, ← e8AngleFromCartan_right_inv φ₂,
    e8CartanFromAngle_eq_gram_mulVec, e8CartanFromAngle_eq_gram_mulVec, h]

/-- Closed dominant Weyl chamber in Euclidean Cartan coordinates `ℝ⁸`. -/
def IsDominantE8Cartan (φ : Fin 8 → ℝ) : Prop :=
  ∀ k : Fin 8, 0 ≤ dotProduct (halfVec ℝ (e8SimpleVec k)) φ

/-- Open (strictly) dominant Weyl chamber in Euclidean Cartan coordinates `ℝ⁸`. -/
def IsStrictDominantE8Cartan (φ : Fin 8 → ℝ) : Prop :=
  ∀ k : Fin 8, 0 < dotProduct (halfVec ℝ (e8SimpleVec k)) φ

theorem isDominantE8Cartan_iff_posRoots (φ : Fin 8 → ℝ) :
    IsDominantE8Cartan φ ↔ ∀ r : E8PosRoot, 0 ≤ dotProduct (halfVec ℝ r.1.1) φ := by
  constructor
  · intro h r
    rw [e8Root_dot_eq_sum_simple]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast r.2 k) (h k)
  · intro h k
    exact h (e8SimplePosRoot k)

theorem isStrictDominantE8Cartan_iff_posRoots (φ : Fin 8 → ℝ) :
    IsStrictDominantE8Cartan φ ↔ ∀ r : E8PosRoot, 0 < dotProduct (halfVec ℝ r.1.1) φ := by
  constructor
  · intro h r
    rw [e8Root_dot_eq_sum_simple]
    have hex : ∃ j : Fin 8, 0 < e8CoordsZ r.1.1 j := by
      by_contra hall
      push Not at hall
      exact e8CoordsZ_ne_zero r.1.2.1 (funext fun k => le_antisymm (hall k) (r.2 k))
    obtain ⟨j, hj⟩ := hex
    exact Finset.sum_pos' (fun k _ => mul_nonneg (by exact_mod_cast r.2 k) (le_of_lt (h k)))
      ⟨j, Finset.mem_univ j, mul_pos (by exact_mod_cast hj) (h j)⟩
  · intro h k
    exact h (e8SimplePosRoot k)

/-- Explicit Euclidean Weyl vector `ρ ∈ ℝ⁸` satisfying `α_k · ρ = 1` for all `8` simple roots. -/
def e8RhoVec : Fin 8 → ℝ :=
  e8AngleFromCartan (fun k => ((CompactE8.e8Gram *ᵥ CompactE8.e8Rho) k : ℝ))

/-- Explicit regular Cartan element `T₀ = e8OfCartan e8RhoVec ∈ e₈^{comp}`. -/
def e8RegCartan : Vec248R := e8OfCartan e8RhoVec

theorem e8RhoVec_dot_simple (k : Fin 8) :
    dotProduct (halfVec ℝ (e8SimpleVec k)) e8RhoVec = 1 := by
  have h1 := congrFun (e8SimpleRootPair_angleFromCartan (fun j => ((CompactE8.e8Gram *ᵥ CompactE8.e8Rho) j : ℝ))) k
  change dotProduct (halfVec ℝ (e8SimpleVec k)) e8RhoVec = _ at h1
  rw [h1]
  have hz : (CompactE8.e8Cartan *ᵥ (CompactE8.e8Gram *ᵥ CompactE8.e8Rho)) k = 1 := by
    rw [Matrix.mulVec_mulVec, CompactE8.e8Cartan_mul_e8Gram, Matrix.one_mulVec]
    fin_cases k <;> rfl
  have hr : (e8CartanR *ᵥ (fun j => ((CompactE8.e8Gram *ᵥ CompactE8.e8Rho) j : ℝ))) k =
      (((CompactE8.e8Cartan *ᵥ (CompactE8.e8Gram *ᵥ CompactE8.e8Rho)) k : ℤ) : ℝ) := by
    simp [e8CartanR, Matrix.mulVec, dotProduct]
  rw [hr, hz]; norm_num

theorem e8RhoVec_strictDominant : IsStrictDominantE8Cartan e8RhoVec := fun k => by
  rw [e8RhoVec_dot_simple]; norm_num

theorem e8RhoVec_posRoot_pos (r : E8PosRoot) : 0 < dotProduct (halfVec ℝ r.1.1) e8RhoVec :=
  (isStrictDominantE8Cartan_iff_posRoots e8RhoVec).mp e8RhoVec_strictDominant r

/-- Exact Cartan adjoint formula on all `248` coordinates of `e₈^{comp}`. -/
theorem e8Bracket_ofCartan (φ : Fin 8 → ℝ) (Y : Vec248R) :
    e8Bracket (e8OfCartan φ) Y =
      e8MkVec 0
        (fun r => -(dotProduct (halfVec ℝ r.1.1) φ) * e8VPart Y r)
        (fun r => (dotProduct (halfVec ℝ r.1.1) φ) * e8UPart Y r) := by
  have hY : Y = e8OfCartan (e8CartanPart Y) +
      (∑ r : E8PosRoot, e8UPart Y r • e8BasisU r) +
      (∑ r : E8PosRoot, e8VPart Y r • e8BasisV r) := by
    apply e8Vec_ext <;> funext i
    · simp only [e8CartanPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change e8CartanPart Y i = e8CartanPart (e8OfCartan (e8CartanPart Y)) i +
        (∑ r : E8PosRoot, e8UPart Y r * e8CartanPart (e8BasisU r) i) +
        (∑ r : E8PosRoot, e8VPart Y r * e8CartanPart (e8BasisV r) i)
      simp [e8OfCartan, e8BasisU, e8BasisV]
    · simp only [e8UPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change e8UPart Y i = e8UPart (e8OfCartan (e8CartanPart Y)) i +
        (∑ r : E8PosRoot, e8UPart Y r * e8UPart (e8BasisU r) i) +
        (∑ r : E8PosRoot, e8VPart Y r * e8UPart (e8BasisV r) i)
      simp [e8OfCartan, e8BasisU, e8BasisV, Pi.single_apply]
    · simp only [e8VPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change e8VPart Y i = e8VPart (e8OfCartan (e8CartanPart Y)) i +
        (∑ r : E8PosRoot, e8UPart Y r * e8VPart (e8BasisU r) i) +
        (∑ r : E8PosRoot, e8VPart Y r * e8VPart (e8BasisV r) i)
      simp [e8OfCartan, e8BasisU, e8BasisV, Pi.single_apply]
  have hsumR : ∀ (s : Finset E8PosRoot) (f : E8PosRoot → Vec248R),
      e8Bracket (e8OfCartan φ) (∑ r ∈ s, f r) = ∑ r ∈ s, e8Bracket (e8OfCartan φ) (f r) := fun s f =>
    Finset.induction_on s (by simp) fun a t ha ih => by
      rw [Finset.sum_insert ha, e8Bracket_add_right, ih, Finset.sum_insert ha]
  have hCC (ψ : Fin 8 → ℝ) : e8Bracket (e8OfCartan φ) (e8OfCartan ψ) = 0 := by
    apply e8FromReal_injective
    rw [e8FromReal_e8Bracket, e8FromReal_zero]
    have h1 : (e8FromReal (e8OfCartan φ)).2 = 0 := funext fun _ => by simp [e8FromReal, e8OfCartan]
    have h2 : (e8FromReal (e8OfCartan ψ)).2 = 0 := funext fun _ => by simp [e8FromReal, e8OfCartan]
    ext i <;> simp [e8CBracket, h1, h2]
  conv_lhs => rw [hY]
  rw [e8Bracket_add_right, e8Bracket_add_right, hCC, zero_add, hsumR, hsumR]
  simp_rw [e8Bracket_smul_right, e8Bracket_cartan_U, e8Bracket_cartan_V, smul_smul]
  apply e8Vec_ext <;> funext i
  · rw [e8CartanPart_mk]
    simp only [e8CartanPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ r : E8PosRoot, (e8UPart Y r * (halfVec ℝ r.1.1 ⬝ᵥ φ)) * e8CartanPart (e8BasisV r) i) +
      (∑ r : E8PosRoot, (e8VPart Y r * -(halfVec ℝ r.1.1 ⬝ᵥ φ)) * e8CartanPart (e8BasisU r) i) = 0
    simp [e8BasisU, e8BasisV]
  · rw [e8UPart_mk]
    simp only [e8UPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ r : E8PosRoot, (e8UPart Y r * (halfVec ℝ r.1.1 ⬝ᵥ φ)) * e8UPart (e8BasisV r) i) +
      (∑ r : E8PosRoot, (e8VPart Y r * -(halfVec ℝ r.1.1 ⬝ᵥ φ)) * e8UPart (e8BasisU r) i) = _
    simp [e8BasisU, e8BasisV, Pi.single_apply]; ring
  · rw [e8VPart_mk]
    simp only [e8VPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ r : E8PosRoot, (e8UPart Y r * (halfVec ℝ r.1.1 ⬝ᵥ φ)) * e8VPart (e8BasisV r) i) +
      (∑ r : E8PosRoot, (e8VPart Y r * -(halfVec ℝ r.1.1 ⬝ᵥ φ)) * e8VPart (e8BasisU r) i) = _
    simp [e8BasisU, e8BasisV, Pi.single_apply]; ring

theorem e8Bracket_ofCartan_ofCartan (φ ψ : Fin 8 → ℝ) :
    e8Bracket (e8OfCartan φ) (e8OfCartan ψ) = 0 := by
  rw [e8Bracket_ofCartan]
  apply e8Vec_ext <;> funext i
  · rw [e8CartanPart_mk]; rfl
  · rw [e8UPart_mk]; simp [e8OfCartan]; rfl
  · rw [e8VPart_mk]; simp [e8OfCartan]; rfl

/-- **Exact Regularity of any Regular Cartan Element:**
if `α_r · φ ≠ 0` for all `120` positive roots, then `[Y, H(φ)] = 0 ↔ Y ∈ t₈`. -/
theorem e8Bracket_regular_cartan_eq_zero_iff {φ : Fin 8 → ℝ}
    (hreg : ∀ r : E8PosRoot, dotProduct (halfVec ℝ r.1.1) φ ≠ 0) (Y : Vec248R) :
    e8Bracket Y (e8OfCartan φ) = 0 ↔ ∃ ψ : Fin 8 → ℝ, Y = e8OfCartan ψ := by
  constructor
  · intro h0
    have h1 : e8Bracket (e8OfCartan φ) Y = 0 := by rw [e8Bracket_skew, h0, neg_zero]
    rw [e8Bracket_ofCartan] at h1
    have hu : e8UPart Y = 0 := funext fun r => by
      have hr := congrFun (congrArg e8VPart h1) r
      simp only [e8VPart_mk, show e8VPart 0 r = 0 from rfl] at hr
      exact (mul_eq_zero.mp hr).resolve_left (hreg r)
    have hv : e8VPart Y = 0 := funext fun r => by
      have hr := congrFun (congrArg e8UPart h1) r
      simp only [e8UPart_mk, show e8UPart 0 r = 0 from rfl] at hr
      exact (mul_eq_zero.mp hr).resolve_left (neg_ne_zero.mpr (hreg r))
    exact ⟨e8CartanPart Y, e8Vec_ext (by simp [e8OfCartan]) (by simp [e8OfCartan, hu])
      (by simp [e8OfCartan, hv])⟩
  · rintro ⟨ψ, rfl⟩
    exact e8Bracket_ofCartan_ofCartan ψ φ

/-- **Exact Regularity of `e8RegCartan`:** `[Y, T₀] = 0 ↔ Y ∈ t₈`. -/
theorem e8Bracket_e8RegCartan_eq_zero_iff (Y : Vec248R) :
    e8Bracket Y e8RegCartan = 0 ↔ ∃ φ : Fin 8 → ℝ, Y = e8OfCartan φ :=
  e8Bracket_regular_cartan_eq_zero_iff (fun r => ne_of_gt (e8RhoVec_posRoot_pos r)) Y

/-! ### 2. `E₈` Cartan Conjugacy, Dominant Chamber Existence, and Torus Conjugacy -/

lemma adCLMOf_e8Bracket_eq (z : Vec248R) :
    adCLMOf e8Bracket e8Bracket_add_right e8Bracket_smul_right z = adCLM z :=
  ContinuousLinearMap.ext fun _ => rfl

lemma e8Exp_act_eq (z : Vec248R) (t : ℝ) (v : Vec248R) :
    (e8Exp z t).1.1 *ᵥ v =
      NormedSpace.exp (t • adCLMOf e8Bracket e8Bracket_add_right e8Bracket_smul_right z) v := by
  change e8ExpMat z t *ᵥ v = _
  rw [e8ExpMat_mulVec, adCLMOf_e8Bracket_eq]; rfl

lemma dotProduct_ofCartan (a b : Fin 8 → ℝ) :
    dotProduct (e8OfCartan a) (e8OfCartan b) = dotProduct a b := by
  rw [dotProduct_eq_e8Parts]; simp [e8OfCartan]

/-- **Dominant Weyl-Chamber Existence for `E₈`:** every `X ∈ e₈^{comp}` is `CompactE8`-conjugate
into the closed dominant Weyl chamber `{e8OfCartan φ | IsDominantE8Cartan φ}`. -/
theorem e8_exists_conj_dominant_cartan (X : Vec248R) :
    ∃ (g : CompactE8) (φ : Fin 8 → ℝ), IsDominantE8Cartan φ ∧ g.1.1 *ᵥ X = e8OfCartan φ := by
  obtain ⟨g₀, hg₀, hmax, hcomm⟩ :=
    hunt_variational_commuting e8Bracket e8Bracket_add_right e8Bracket_smul_right
      e8Bracket_skew dotProduct_e8Bracket_skew CompactE8 isClosed_compactE8.isCompact
      (fun z t => ⟨(e8Exp z t).1, (e8Exp z t).2, e8Exp_act_eq z t⟩) X e8RegCartan
  obtain ⟨φ, hφ⟩ := (e8Bracket_e8RegCartan_eq_zero_iff (g₀.1 *ᵥ X)).mp hcomm
  refine ⟨⟨g₀, hg₀⟩, φ, fun k => ?_, hφ⟩
  let r := e8SimplePosRoot k
  let h : Matrix.orthogonalGroup (Fin 248) ℝ := (e8RootRefl r).1 * g₀
  have hh : h ∈ CompactE8 := CompactE8.mul_mem (e8RootRefl r).2 hg₀
  have hact : h.1 *ᵥ X = e8OfCartan (e8RootReflect r φ) := by
    change ((e8RootRefl r).1.1 * g₀.1) *ᵥ X = _
    rw [← Matrix.mulVec_mulVec, hφ, e8RootRefl_mulVec_cartan]
  have hle := hmax h hh
  rw [hact, hφ, e8RegCartan, dotProduct_ofCartan, dotProduct_ofCartan] at hle
  have hdiff : dotProduct (e8RootReflect r φ) e8RhoVec =
      dotProduct φ e8RhoVec - dotProduct (halfVec ℝ (e8SimpleVec k)) φ := by
    simp only [e8RootReflect, r, e8SimplePosRoot, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      e8RhoVec_dot_simple k, mul_one]
  linarith

/-- **`E₈` Lie-Algebra Cartan Conjugacy:** every `X ∈ e₈^{comp}` is `CompactE8`-conjugate into
the rank-8 Cartan subalgebra `t₈`. -/
theorem e8_exists_conj_cartan (X : Vec248R) :
    ∃ (g : CompactE8) (φ : Fin 8 → ℝ), g.1.1 *ᵥ X = e8OfCartan φ := by
  obtain ⟨g, φ, _, hφ⟩ := e8_exists_conj_dominant_cartan X
  exact ⟨g, φ, hφ⟩

private lemma e8Exp_smul_one (x : Vec248R) (t : ℝ) : e8Exp (t • x) 1 = e8Exp x t := by
  have had : adCLM (t • x) = t • adCLM x :=
    ContinuousLinearMap.ext fun y => e8Bracket_smul_left t x y
  apply Subtype.ext; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
  change e8ExpMat (t • x) 1 *ᵥ Pi.single j 1 = e8ExpMat x t *ᵥ Pi.single j 1
  rw [e8ExpMat_mulVec, e8ExpMat_mulVec, e8ExpCLM, e8ExpCLM, one_smul, had]

/-- **`E₈` Exponential-Image Maximal-Torus Conjugacy:** every one-parameter exponential element
`e8Exp X t` is `CompactE8`-conjugate into the rank-8 maximal torus `e8Torus`. -/
theorem e8_exp_exists_conj_torus (X : Vec248R) (t : ℝ) :
    ∃ (g : CompactE8) (θ : Fin 8 → ℝ), g * e8Exp X t * g⁻¹ = e8Torus θ := by
  obtain ⟨g, φ, hφ⟩ := e8_exists_conj_cartan X
  refine ⟨g, e8CartanFromAngle (t • φ), ?_⟩
  rw [e8Exp_conj, hφ, ← e8Exp_smul_one, ← e8OfCartan_smul, ← e8TorusRaw_eq_e8Exp,
    e8Torus, e8AngleFromCartan_right_inv]

/-! ### 3. Chevalley Restriction Uniqueness and Exact Dual-Coxeter Killing Form (`2 h∨ = 60`) -/

/-- **Chevalley Restriction Injectivity on `e₈^{comp}`:**
two `CompactE8`-invariant functions on `ℝ²⁴⁸` agreeing on the closed dominant Weyl chamber are equal. -/
theorem e8_chevalley_restriction_injective (f₁ f₂ : Vec248R → ℂ)
    (hinv₁ : ∀ (g : CompactE8) (X : Vec248R), f₁ (g.1.1 *ᵥ X) = f₁ X)
    (hinv₂ : ∀ (g : CompactE8) (X : Vec248R), f₂ (g.1.1 *ᵥ X) = f₂ X)
    (hdom : ∀ φ : Fin 8 → ℝ, IsDominantE8Cartan φ → f₁ (e8OfCartan φ) = f₂ (e8OfCartan φ)) :
    f₁ = f₂ := by
  funext X
  obtain ⟨g, φ, hd, hg⟩ := e8_exists_conj_dominant_cartan X
  rw [← hinv₁ g X, ← hinv₂ g X, hg, hdom φ hd]

/-- **Torus Determination of Class Functions on `e8Exp(ℝ²⁴⁸)`:**
two conjugation-invariant functions on `CompactE8` agreeing on `e8Torus` agree on every `e8Exp X t`. -/
theorem e8_exp_classFn_determined_on_torus (f₁ f₂ : CompactE8 → ℂ)
    (hconj₁ : ∀ g h : CompactE8, f₁ (g * h * g⁻¹) = f₁ h)
    (hconj₂ : ∀ g h : CompactE8, f₂ (g * h * g⁻¹) = f₂ h)
    (htorus : ∀ θ : Fin 8 → ℝ, f₁ (e8Torus θ) = f₂ (e8Torus θ))
    (X : Vec248R) (t : ℝ) : f₁ (e8Exp X t) = f₂ (e8Exp X t) := by
  obtain ⟨g, θ, hg⟩ := e8_exp_exists_conj_torus X t
  rw [← hconj₁ g (e8Exp X t), ← hconj₂ g (e8Exp X t), hg, htorus θ]

/-- Concrete `248 × 248` matrix representation of `ad X` on `e₈^{comp}`. -/
def e8AdMat (X : Vec248R) : Mat248R := Matrix.of fun i j => e8Bracket X (Pi.single j 1) i

lemma e8AdMat_mulVec (X v : Vec248R) : e8AdMat X *ᵥ v = e8Bracket X v := by
  have hv : v = ∑ j : Fin 248, v j • Pi.single j (1 : ℝ) := funext fun i => by
    simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∀ (s : Finset (Fin 248)) (f : Fin 248 → Vec248R),
      e8Bracket X (∑ j ∈ s, f j) = ∑ j ∈ s, e8Bracket X (f j) := fun s f =>
    Finset.induction_on s (by simp) fun a t ha ih => by
      rw [Finset.sum_insert ha, e8Bracket_add_right, ih, Finset.sum_insert ha]
  conv_rhs => rw [hv, hsum]
  simp_rw [e8Bracket_smul_right]
  funext i; simp [e8AdMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma e8AdMat_conj (g : CompactE8) (X : Vec248R) :
    e8AdMat (g.1.1 *ᵥ X) = g.1.1 * e8AdMat X * g.1.1ᵀ :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [e8AdMat_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e8AdMat_mulVec, ← g.2,
      Matrix.mulVec_mulVec, orth_mul_t g.1, Matrix.one_mulVec]

private lemma spinor_cov_sum (i j : Fin 8) :
    ∑ t : NegChiralState 7,
      (spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) *
      (spinorVec (Fin.snoc t.1 true : FockState 8) j : ℝ) = if i = j then 64 else 0 := by
  have hcard : Fintype.card (NegChiralState 7) = 64 := by
    rw [Fintype.card_subtype]; simpa [chiralStates] using chiralStates_card (by decide : 1 ≤ 7) false
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsq (t : NegChiralState 7) :
        (spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) *
        (spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) = 1 := by
      unfold spinorVec; cases (Fin.snoc t.1 true : FockState 8) i <;> norm_num
    simp [hsq, hcard]
  · simp only [hij, ↓reduceIte]
    have hex : ∃ a b : Fin 7, a ≠ b ∧ (a.castSucc = i ∨ a.castSucc = j) ∧ b.castSucc ≠ i ∧ b.castSucc ≠ j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    obtain ⟨a, b, hab, ha_mem, hb_ne_i, hb_ne_j⟩ := hex
    let flipRaw : FockState 7 → FockState 7 := fun f k => if k = a ∨ k = b then !f k else f k
    have hflip_inv (f : FockState 7) : flipRaw (flipRaw f) = f := funext fun k => by
      dsimp only [flipRaw]; split_ifs <;> simp
    have hflip_odd (f : FockState 7) (hf : Odd (hammingWeight f)) : Odd (hammingWeight (flipRaw f)) := by
      have h1 (g : FockState 7) : hammingWeight g = ∑ k : Fin 7, if g k = true then 1 else 0 := by
        simp [hammingWeight, Finset.sum_boole]
      have hpar : (hammingWeight (flipRaw f) : ℤ) - (hammingWeight f : ℤ) =
          (if !f a = true then 1 else 0) - (if f a = true then 1 else 0) +
          ((if !f b = true then 1 else 0) - (if f b = true then 1 else 0)) := by
        rw [h1, h1]; push_cast; rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_add a b hab (fun k _ hk => by simp [flipRaw, hk.1, hk.2]) (by simp) (by simp)]
        simp [flipRaw]
      obtain ⟨m, hm⟩ := hf
      cases hfa : f a <;> cases hfb : f b <;> simp [hfa, hfb] at hpar
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
      · exact ⟨m, by omega⟩
      · exact ⟨m - 1, by omega⟩
    let flip : NegChiralState 7 ≃ NegChiralState 7 :=
      { toFun := fun t => ⟨flipRaw t.1, hflip_odd t.1 t.2⟩
        invFun := fun t => ⟨flipRaw t.1, hflip_odd t.1 t.2⟩
        left_inv := fun t => Subtype.ext (hflip_inv t.1)
        right_inv := fun t => Subtype.ext (hflip_inv t.1) }
    have hneg (t : NegChiralState 7) :
        (spinorVec (Fin.snoc (flip t).1 true : FockState 8) i : ℝ) *
        (spinorVec (Fin.snoc (flip t).1 true : FockState 8) j : ℝ) =
        -((spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) *
          (spinorVec (Fin.snoc t.1 true : FockState 8) j : ℝ)) := by
      have hval (k : Fin 8) : (spinorVec (Fin.snoc (flip t).1 true : FockState 8) k : ℝ) =
          if k = a.castSucc ∨ k = b.castSucc then -(spinorVec (Fin.snoc t.1 true : FockState 8) k : ℝ)
          else (spinorVec (Fin.snoc t.1 true : FockState 8) k : ℝ) := by
        refine Fin.lastCases ?_ (fun m => ?_) k
        · have h1 : (Fin.last 7 : Fin 8) ≠ a.castSucc := (Fin.castSucc_lt_last a).ne'
          have h2 : (Fin.last 7 : Fin 8) ≠ b.castSucc := (Fin.castSucc_lt_last b).ne'
          simp only [h1, h2, or_self, ↓reduceIte, spinorVec, Fin.snoc_last]
        · simp only [Fin.castSucc_inj, spinorVec, Fin.snoc_castSucc, flip, Equiv.coe_fn_mk, flipRaw]
          by_cases h : m = a ∨ m = b
          · cases t.1 m <;> simp [h]
          · simp [h]
      rw [hval i, hval j]
      rcases ha_mem with rfl | rfl
      · have hne' : j ≠ a.castSucc := Ne.symm hij
        simp [hne', Ne.symm hb_ne_j]
      · simp [hij, Ne.symm hb_ne_i]
    have hsum : ∑ t : NegChiralState 7,
        (spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) *
        (spinorVec (Fin.snoc t.1 true : FockState 8) j : ℝ) =
      -(∑ t : NegChiralState 7,
        (spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) *
        (spinorVec (Fin.snoc t.1 true : FockState 8) j : ℝ)) := by
      conv_lhs => rw [← Equiv.sum_comp flip]
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

/-- **Exact Dual-Coxeter Root-Square Identity (`h∨(E₈) = 30`):**
`∑_{r ∈ Φ⁺(E₈)} (α_r · φ)² = 30 · ‖φ‖²`. -/
theorem e8_sum_posRoot_sq (φ : Fin 8 → ℝ) :
    ∑ r : E8PosRoot, (dotProduct (halfVec ℝ r.1.1) φ) ^ 2 = 30 * dotProduct φ φ := by
  rw [← Equiv.sum_comp e8PosSplitEquiv.symm, Fintype.sum_sum_type]
  have hD8 : ∑ x : D8Pair × Bool,
      (dotProduct (halfVec ℝ (e8PosSplitEquiv.symm (Sum.inl x)).1.1) φ) ^ 2 = 14 * dotProduct φ φ := by
    rw [Fintype.sum_prod_type]
    have hterm (p : D8Pair) : ∑ b : Bool,
        (dotProduct (halfVec ℝ (e8PosSplitEquiv.symm (Sum.inl (p, b))).1.1) φ) ^ 2 =
        2 * (φ p.1.1 ^ 2 + φ p.1.2 ^ 2) := by
      have hdot (b : Bool) : dotProduct (halfVec ℝ (e8PosSplitEquiv.symm (Sum.inl (p, b))).1.1) φ =
          (if b then φ p.1.1 else -φ p.1.1) + φ p.1.2 := by
        change ∑ i : Fin 8, halfVec ℝ (d8Vec (p, b, true)) i * φ i = _
        rw [Finset.sum_eq_add p.1.1 p.1.2 (ne_of_lt p.2)
          (fun j _ hj => by simp [halfVec, d8Vec, hj.1, hj.2]) (by simp) (by simp)]
        cases b <;> simp [halfVec, d8Vec, ne_of_lt p.2, ne_of_gt p.2]
      rw [Fintype.sum_bool, hdot true, hdot false]; simp; ring
    simp_rw [hterm]
    have h28 : ∑ p : D8Pair, (φ p.1.1 ^ 2 + φ p.1.2 ^ 2) = 7 * dotProduct φ φ := by
      have hfilt : ∑ p : D8Pair, (φ p.1.1 ^ 2 + φ p.1.2 ^ 2) =
          ∑ i : Fin 8, ∑ j : Fin 8, if i < j then φ i ^ 2 + φ j ^ 2 else 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2)
          (fun p => by simp) (fun p => φ p.1 ^ 2 + φ p.2 ^ 2)]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [hfilt]
      simp [dotProduct, Fin.sum_univ_eight]; ring
    rw [← Finset.mul_sum, h28]; ring
  have hSpin : ∑ t : NegChiralState 7,
      (dotProduct (halfVec ℝ (e8PosSplitEquiv.symm (Sum.inr t)).1.1) φ) ^ 2 = 16 * dotProduct φ φ := by
    have hexp (t : NegChiralState 7) :
        (dotProduct (halfVec ℝ (e8PosSplitEquiv.symm (Sum.inr t)).1.1) φ) ^ 2 =
        (1 / 4 : ℝ) * ∑ i : Fin 8, ∑ j : Fin 8,
          ((spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) *
           (spinorVec (Fin.snoc t.1 true : FockState 8) j : ℝ)) * (φ i * φ j) := by
      change (∑ i : Fin 8, ((spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) / 2) * φ i) ^ 2 = _
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsw : ∑ i : Fin 8, ∑ t : NegChiralState 7, ∑ j : Fin 8,
        ((spinorVec (Fin.snoc t.1 true : FockState 8) i : ℝ) *
         (spinorVec (Fin.snoc t.1 true : FockState 8) j : ℝ)) * (φ i * φ j) =
      ∑ i : Fin 8, ∑ j : Fin 8, (if i = j then (64 : ℝ) else 0) * (φ i * φ j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, spinor_cov_sum i j]
    rw [hsw]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      dotProduct]
    ring
  rw [hD8, hSpin]; ring

/-- **Exact Cartan Killing-Form Trace (`2 h∨(E₈) = 60`):**
`Tr((ad(e8OfCartan φ))²) = -60 · ‖φ‖²`. -/
theorem e8_ad_sq_trace_cartan (φ : Fin 8 → ℝ) :
    (e8AdMat (e8OfCartan φ) * e8AdMat (e8OfCartan φ)).trace = -60 * dotProduct φ φ := by
  have hdiag (idx : Fin 248) :
      (e8AdMat (e8OfCartan φ) * e8AdMat (e8OfCartan φ)) idx idx =
        e8Bracket (e8OfCartan φ) (e8Bracket (e8OfCartan φ) (Pi.single idx 1)) idx := by
    have h := congrFun (by rw [← Matrix.mulVec_mulVec, e8AdMat_mulVec, e8AdMat_mulVec] :
      (e8AdMat (e8OfCartan φ) * e8AdMat (e8OfCartan φ)) *ᵥ Pi.single idx 1 =
        e8Bracket (e8OfCartan φ) (e8Bracket (e8OfCartan φ) (Pi.single idx 1))) idx
    simpa [Matrix.mulVec_single] using h
  change ∑ idx : Fin 248, (e8AdMat (e8OfCartan φ) * e8AdMat (e8OfCartan φ)) idx idx = _
  simp_rw [hdiag]
  rw [← Equiv.sum_comp e8IdxEquiv248]; simp only [Fintype.sum_sum_type]
  have hC : ∑ k : Fin 8, e8Bracket (e8OfCartan φ)
      (e8Bracket (e8OfCartan φ) (Pi.single (e8IdxEquiv248 (Sum.inl k)) 1))
      (e8IdxEquiv248 (Sum.inl k)) = 0 := Finset.sum_eq_zero fun k _ => by
    rw [e8Bracket_ofCartan, e8Bracket_ofCartan]; change e8CartanPart (e8MkVec 0 _ _) k = 0; simp
  have hU : ∑ r : E8PosRoot, e8Bracket (e8OfCartan φ)
      (e8Bracket (e8OfCartan φ) (Pi.single (e8IdxEquiv248 (Sum.inr (Sum.inl r))) 1))
      (e8IdxEquiv248 (Sum.inr (Sum.inl r))) =
      -(∑ r : E8PosRoot, (dotProduct (halfVec ℝ r.1.1) φ) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [e8Bracket_ofCartan, e8Bracket_ofCartan]
    change e8UPart (e8MkVec 0 _ _) r = _
    rw [e8UPart_mk, e8VPart_mk]
    simp only [e8UPart, Pi.single_eq_same]; ring
  have hV : ∑ r : E8PosRoot, e8Bracket (e8OfCartan φ)
      (e8Bracket (e8OfCartan φ) (Pi.single (e8IdxEquiv248 (Sum.inr (Sum.inr r))) 1))
      (e8IdxEquiv248 (Sum.inr (Sum.inr r))) =
      -(∑ r : E8PosRoot, (dotProduct (halfVec ℝ r.1.1) φ) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [e8Bracket_ofCartan, e8Bracket_ofCartan]
    change e8VPart (e8MkVec 0 _ _) r = _
    rw [e8VPart_mk, e8UPart_mk]
    simp only [e8VPart, Pi.single_eq_same]; ring
  rw [hC, hU, hV, e8_sum_posRoot_sq]; ring

/-- **Exact Quadratic Killing Form on All of `e₈^{comp} ≅ ℝ²⁴⁸`:**
`Tr((ad X)²) = -60 · ‖X‖²` for every `X ∈ ℝ²⁴⁸`, deduced from Cartan conjugacy. -/
theorem e8_ad_sq_trace (X : Vec248R) :
    (e8AdMat X * e8AdMat X).trace = -60 * dotProduct X X := by
  obtain ⟨g, φ, hg⟩ := e8_exists_conj_cartan X
  have htr : (e8AdMat (g.1.1 *ᵥ X) * e8AdMat (g.1.1 *ᵥ X)).trace = (e8AdMat X * e8AdMat X).trace := by
    rw [e8AdMat_conj]
    have hmul : (g.1.1 * e8AdMat X * g.1.1ᵀ) * (g.1.1 * e8AdMat X * g.1.1ᵀ) =
        g.1.1 * (e8AdMat X * e8AdMat X) * g.1.1ᵀ := by
      calc (g.1.1 * e8AdMat X * g.1.1ᵀ) * (g.1.1 * e8AdMat X * g.1.1ᵀ)
          = g.1.1 * e8AdMat X * (g.1.1ᵀ * g.1.1) * e8AdMat X * g.1.1ᵀ := by simp only [Matrix.mul_assoc]
        _ = g.1.1 * (e8AdMat X * e8AdMat X) * g.1.1ᵀ := by rw [orth_t_mul g.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, orth_t_mul g.1, Matrix.one_mul]
  rw [← htr, hg, e8_ad_sq_trace_cartan, ← dotProduct_ofCartan, ← hg, orth_dot g.1]

/-- **Exact Bilinear Killing Form on `e₈^{comp}` (`2 h∨(E₈) = 60`):**
`Tr(ad X · ad Y) = -60 · ⟨X, Y⟩` for all `X, Y ∈ ℝ²⁴⁸`. -/
theorem e8_killing_form_eq_neg_sixty_dot (X Y : Vec248R) :
    (e8AdMat X * e8AdMat Y).trace = -60 * dotProduct X Y := by
  have hadd : e8AdMat (X + Y) = e8AdMat X + e8AdMat Y :=
    Matrix.ext_of_mulVec_single fun j => by
      rw [Matrix.add_mulVec, e8AdMat_mulVec, e8AdMat_mulVec, e8AdMat_mulVec, e8Bracket_add_left]
  have h1 := e8_ad_sq_trace (X + Y)
  have h2 := e8_ad_sq_trace X
  have h3 := e8_ad_sq_trace Y
  rw [hadd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_mul_comm (e8AdMat Y) (e8AdMat X),
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm Y X] at h1
  linarith

end
end EverythingIsALie.CompactLie.E8Group
