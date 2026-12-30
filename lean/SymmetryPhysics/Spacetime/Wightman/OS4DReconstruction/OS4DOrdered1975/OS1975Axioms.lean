/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DWightmanBridge
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975ProdSeminorm

/-!
# Exact 1975 Osterwalder–Schrader Axioms (`OS1975SchwingerSystem4D`)

Defines the exact 1975 Osterwalder–Schrader Euclidean scalar axiom system in 4D without either
strengthening of `OSSchwingerSystem4D`:

- **Coincidence-Free Test Space `𝒮₀(ℝ^{4n})` (`ZeroAtCoincidences n`, `S0Config n`):**
  The closed `ℂ`-subspace of `SchwartzConfig n` consisting of Schwartz functions all of whose
  iterated Fréchet derivatives vanish on every coincidence diagonal `x_i = x_j` (`i ≠ j`).
- **Strictly Time-Ordered Positive-Time Support (`OrderedPositiveSupport n`, `OrderedOSWord`):**
  Schwartz functions supported in `{x ∈ ℝ^{4n} | 0 < x₀⁰ < x₁⁰ < … < x_{n-1}⁰}`, proved to lie
  inside `ZeroAtCoincidences n`.
- **Exact 1975 Axioms (`OS1975SchwingerSystem4D`):**
  - `(E0)` Temperedness on `S0Config n` (NOT required to extend to `SchwartzConfig n`) and
    vacuum normalization `S 0 ⟨prodSchwartz Fin.elim0, _⟩ = 1`;
  - `(E0')` Linear growth condition with factorial constant `C₁ · C₂^n · (n!)^β` AND total
    Schwartz seminorm order `≤ s · n` on `ℝ^{4n}` for one fixed `s : ℕ` independent of `n`;
  - `(E1)` Euclidean invariance under `ℝ⁴` translations and proper rotations `SO(4)` (`det = 1`);
  - `(E2)` Strictly time-ordered reflection positivity on finite linear combinations of
    strictly time-ordered positive-time test words (`0 < t₁ < … < t_k`);
  - `(E3)` Full `Equiv.Perm (Fin n)` permutation symmetry on `S0Config n`.
- **Optional `(E4)` Euclidean Clustering (`SatisfiesEuclideanCluster1975`)** on `S0Config`.
- **Forgetful Functor (`OSSchwingerSystem4D.toOS1975`):** Converts every `OSSchwingerSystem4D`
  into an `OS1975SchwingerSystem4D` using `prod_sum_seminorm_le_sum_seminorm_prodSchwartz`
  (converting per-factor order `s` to total order `s · n` with explicit constant `((s + 1)²)^n`).
  This forgetful functor is NOT injective because contact terms supported on diagonals `x_i = x_j`
  are forgotten.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

/-! ### Section 1: Coincidence-Free Test Space `𝒮₀(ℝ^{4n})` and Symmetry Equivalences -/

/-- The closed `ℂ`-subspace `𝒮₀(ℝ^{4n}) ⊆ 𝒮(ℝ^{4n})` of Schwartz functions all of whose iterated
Fréchet derivatives vanish on every coincidence diagonal `x i = x j` (`i ≠ j`). -/
def ZeroAtCoincidences (n : ℕ) : Submodule ℂ (SchwartzConfig n) where
  carrier := { Φ : SchwartzConfig n |
    ∀ (i j : Fin n), i ≠ j → ∀ (x : Fin n → Momentum), x i = x j →
      ∀ k : ℕ, iteratedFDeriv ℝ k (⇑Φ) x = 0 }
  add_mem' := fun {Φ Ψ} hΦ hΨ i j hij x hxy k => by
    have hadd : (⇑(Φ + Ψ) : (Fin n → Momentum) → ℂ) = ⇑Φ + ⇑Ψ := rfl
    rw [hadd, iteratedFDeriv_add_apply ((Φ.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      ((Ψ.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      hΦ i j hij x hxy k, hΨ i j hij x hxy k, add_zero]
  zero_mem' := fun _ _ _ x _ k => by
    have hz : (⇑(0 : SchwartzConfig n) : (Fin n → Momentum) → ℂ) = fun _ => 0 := rfl
    rw [hz, iteratedFDeriv_fun_zero, Pi.zero_apply]
  smul_mem' := fun c {Φ} hΦ i j hij x hxy k => by
    have hsm : (⇑(c • Φ) : (Fin n → Momentum) → ℂ) = c • ⇑Φ := rfl
    rw [hsm, iteratedFDeriv_const_smul_apply ((Φ.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      hΦ i j hij x hxy k, smul_zero]

/-- The coinciding-point-vanishing Schwartz subspace `𝒮₀(ℝ^{4n})` with its subspace topology. -/
abbrev S0Config (n : ℕ) : Type := ZeroAtCoincidences n

lemma mem_zeroAtCoincidences_zero (Φ : SchwartzConfig 0) : Φ ∈ ZeroAtCoincidences 0 :=
  fun i => Fin.elim0 i

lemma mem_zeroAtCoincidences_one (Φ : SchwartzConfig 1) : Φ ∈ ZeroAtCoincidences 1 :=
  fun i j hij => absurd (Subsingleton.elim i j) hij

/-- `ZeroAtCoincidences n` is a closed subspace of `SchwartzConfig n`. -/
theorem isClosed_zeroAtCoincidences (n : ℕ) :
    IsClosed (ZeroAtCoincidences n : Set (SchwartzConfig n)) := by
  rw [isClosed_iff_forall_filter]
  intro Φ l hl hle hlim i j hij x hxy k
  have hzero_lim : Tendsto (fun Ψ : SchwartzConfig n => SchwartzMap.seminorm ℂ 0 k (Ψ - Φ)) l (𝓝 0) := by
    have hcont : Continuous (fun Ψ : SchwartzConfig n => SchwartzMap.seminorm ℂ 0 k (Ψ - Φ)) :=
      ((schwartz_withSeminorms ℂ (Fin n → Momentum) ℂ).continuous_seminorm (0, k)).comp
        (continuous_id.sub continuous_const)
    have h0 := (hcont.tendsto Φ).comp hlim
    have heq : ((fun Ψ : SchwartzConfig n => SchwartzMap.seminorm ℂ 0 k (Ψ - Φ)) ∘ fun x => x) =
        (fun Ψ : SchwartzConfig n => SchwartzMap.seminorm ℂ 0 k (Ψ - Φ)) := rfl
    rw [heq, sub_self, map_zero] at h0
    exact h0
  have hnorm_le : ∀ᶠ Ψ in l, ‖iteratedFDeriv ℝ k (⇑Φ) x‖ ≤ SchwartzMap.seminorm ℂ 0 k (Ψ - Φ) := by
    refine Filter.mem_of_superset (Filter.le_principal_iff.mp hle) fun Ψ hΨ => ?_
    have hsub : iteratedFDeriv ℝ k (⇑(Ψ - Φ)) x = -iteratedFDeriv ℝ k (⇑Φ) x := by
      have h1 : (⇑(Ψ - Φ) : (Fin n → Momentum) → ℂ) = ⇑Ψ - ⇑Φ := rfl
      rw [h1, iteratedFDeriv_sub_apply ((Ψ.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        ((Φ.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        hΨ i j hij x hxy k, zero_sub]
    have hsem := SchwartzMap.le_seminorm ℂ 0 k (Ψ - Φ) x
    rw [pow_zero, one_mul, hsub, norm_neg] at hsem
    exact hsem
  have hle0 : ‖iteratedFDeriv ℝ k (⇑Φ) x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero_lim hnorm_le
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- Continuous linear inclusion `𝒮₀(ℝ^{4n}) ↪ 𝒮(ℝ^{4n})`. -/
def s0Incl (n : ℕ) : S0Config n →L[ℂ] SchwartzConfig n :=
  ⟨(ZeroAtCoincidences n).subtype, continuous_subtype_val⟩

lemma transConfigSchwartz_mem_zeroAtCoincidences {n : ℕ} (a : Momentum) {Φ : SchwartzConfig n}
    (hΦ : Φ ∈ ZeroAtCoincidences n) : transConfigSchwartz n a Φ ∈ ZeroAtCoincidences n := by
  intro i j hij x hxy k
  have hfun : (⇑(transConfigSchwartz n a Φ) : (Fin n → Momentum) → ℂ) =
      fun y => Φ (y - fun _ => a) := funext fun y => transConfigSchwartz_apply a Φ y
  rw [hfun, iteratedFDeriv_comp_sub]
  exact hΦ i j hij (x - fun _ => a) (by simp [hxy]) k

lemma so4ConfigSchwartz_mem_zeroAtCoincidences {n : ℕ} (R : SO4) {Φ : SchwartzConfig n}
    (hΦ : Φ ∈ ZeroAtCoincidences n) : so4ConfigSchwartz n R Φ ∈ ZeroAtCoincidences n := by
  intro i j hij x hxy k
  let e : (Fin n → Momentum) →L[ℝ] (Fin n → Momentum) := (so4ConfigCLE n R).symm.toContinuousLinearMap
  have hfun : (⇑(so4ConfigSchwartz n R Φ) : (Fin n → Momentum) → ℂ) = ⇑Φ ∘ e :=
    funext fun y => so4ConfigSchwartz_apply n R Φ y
  rw [hfun, e.iteratedFDeriv_comp_right (n := k) ((Φ.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := k) le_rfl]
  have he : e x i = e x j := by change R.1ᵀ *ᵥ x i = R.1ᵀ *ᵥ x j; rw [hxy]
  rw [hΦ i j hij (e x) he k]
  ext v; simp

lemma permConfigSchwartz_mem_zeroAtCoincidences {n : ℕ} (σ : Equiv.Perm (Fin n)) {Φ : SchwartzConfig n}
    (hΦ : Φ ∈ ZeroAtCoincidences n) : permConfigSchwartz n σ Φ ∈ ZeroAtCoincidences n := by
  intro i j hij x hxy k
  let e : (Fin n → Momentum) →L[ℝ] (Fin n → Momentum) := (permConfigCLE n σ).toContinuousLinearMap
  have hfun : (⇑(permConfigSchwartz n σ Φ) : (Fin n → Momentum) → ℂ) = ⇑Φ ∘ e :=
    funext fun y => permConfigSchwartz_apply n σ Φ y
  rw [hfun, e.iteratedFDeriv_comp_right (n := k) ((Φ.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := k) le_rfl]
  have hij' : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
  have he : e x (σ.symm i) = e x (σ.symm j) := by
    change x (σ (σ.symm i)) = x (σ (σ.symm j)); simp [hxy]
  rw [hΦ (σ.symm i) (σ.symm j) hij' (e x) he k]
  ext v; simp

/-- Simultaneous `ℝ⁴` translation equivalence on `S0Config n`. -/
def transS0Config (n : ℕ) (a : Momentum) : S0Config n ≃L[ℂ] S0Config n where
  toFun Φ := ⟨transConfigSchwartz n a Φ.1, transConfigSchwartz_mem_zeroAtCoincidences a Φ.2⟩
  invFun Φ := ⟨transConfigSchwartz n (-a) Φ.1, transConfigSchwartz_mem_zeroAtCoincidences (-a) Φ.2⟩
  map_add' Φ Ψ := Subtype.ext (map_add (transConfigSchwartz n a) Φ.1 Ψ.1)
  map_smul' c Φ := Subtype.ext (map_smul (transConfigSchwartz n a) c Φ.1)
  left_inv Φ := Subtype.ext (by ext x; simp [transConfigSchwartz_apply, sub_neg_eq_add])
  right_inv Φ := Subtype.ext (by ext x; simp [transConfigSchwartz_apply, sub_neg_eq_add])
  continuous_toFun := ((transConfigSchwartz n a).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((transConfigSchwartz n (-a)).continuous.comp continuous_subtype_val).subtype_mk _

private lemma so4_inv_val (R : SO4) : (R⁻¹).1 = R.1ᵀ := by
  have hRRt : R.1 * R.1ᵀ = 1 := R.2.1.2
  have h1 : (R⁻¹).1 * R.1 = 1 := by change (R⁻¹ * R).1 = 1; rw [inv_mul_cancel]; rfl
  calc (R⁻¹).1 = (R⁻¹).1 * (R.1 * R.1ᵀ) := by rw [hRRt, Matrix.mul_one]
    _ = ((R⁻¹).1 * R.1) * R.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = R.1ᵀ := by rw [h1, Matrix.one_mul]

/-- Simultaneous `SO(4)` rotation equivalence on `S0Config n`. -/
def so4S0Config (n : ℕ) (R : SO4) : S0Config n ≃L[ℂ] S0Config n where
  toFun Φ := ⟨so4ConfigSchwartz n R Φ.1, so4ConfigSchwartz_mem_zeroAtCoincidences R Φ.2⟩
  invFun Φ := ⟨so4ConfigSchwartz n R⁻¹ Φ.1, so4ConfigSchwartz_mem_zeroAtCoincidences R⁻¹ Φ.2⟩
  map_add' Φ Ψ := Subtype.ext (map_add (so4ConfigSchwartz n R) Φ.1 Ψ.1)
  map_smul' c Φ := Subtype.ext (map_smul (so4ConfigSchwartz n R) c Φ.1)
  left_inv Φ := Subtype.ext (by
    ext x
    change Φ.1 (fun k => R.1ᵀ *ᵥ ((R⁻¹).1ᵀ *ᵥ x k)) = Φ.1 x
    congr 1; funext k
    have hRtR : R.1ᵀ * R.1 = 1 := R.2.1.1
    rw [Matrix.mulVec_mulVec, so4_inv_val R, Matrix.transpose_transpose, hRtR, Matrix.one_mulVec])
  right_inv Φ := Subtype.ext (by
    ext x
    change Φ.1 (fun k => (R⁻¹).1ᵀ *ᵥ (R.1ᵀ *ᵥ x k)) = Φ.1 x
    congr 1; funext k
    have hRRt : R.1 * R.1ᵀ = 1 := R.2.1.2
    rw [Matrix.mulVec_mulVec, so4_inv_val R, Matrix.transpose_transpose, hRRt, Matrix.one_mulVec])
  continuous_toFun := ((so4ConfigSchwartz n R).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((so4ConfigSchwartz n R⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

/-- Coordinate-permutation equivalence on `S0Config n`. -/
def permS0Config (n : ℕ) (σ : Equiv.Perm (Fin n)) : S0Config n ≃L[ℂ] S0Config n where
  toFun Φ := ⟨permConfigSchwartz n σ Φ.1, permConfigSchwartz_mem_zeroAtCoincidences σ Φ.2⟩
  invFun Φ := ⟨permConfigSchwartz n σ⁻¹ Φ.1, permConfigSchwartz_mem_zeroAtCoincidences σ⁻¹ Φ.2⟩
  map_add' Φ Ψ := Subtype.ext (map_add (permConfigSchwartz n σ) Φ.1 Ψ.1)
  map_smul' c Φ := Subtype.ext (map_smul (permConfigSchwartz n σ) c Φ.1)
  left_inv Φ := Subtype.ext (by ext x; simp [permConfigSchwartz_apply])
  right_inv Φ := Subtype.ext (by ext x; simp [permConfigSchwartz_apply])
  continuous_toFun := ((permConfigSchwartz n σ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((permConfigSchwartz n σ⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

/-! ### Section 2: Strictly Time-Ordered Support and `OrderedOSWord` -/

/-- Strict Euclidean time ordering `x₀⁰ < x₁⁰ < … < x_{n-1}⁰`. -/
def IsStrictlyTimeOrdered {n : ℕ} (x : Fin n → Momentum) : Prop :=
  ∀ i j : Fin n, i < j → x i 0 < x j 0

/-- Strict positive Euclidean time ordering `0 < x₀⁰ < x₁⁰ < … < x_{n-1}⁰`. -/
def IsStrictlyOrderedPos {n : ℕ} (x : Fin n → Momentum) : Prop :=
  (∀ i : Fin n, 0 < x i 0) ∧ IsStrictlyTimeOrdered x

/-- Every Schwartz function vanishing outside strictly ordered Euclidean times lies in
`ZeroAtCoincidences n` (including along all boundary diagonals `x_i = x_j`). -/
theorem mem_zeroAtCoincidences_of_strictlyTimeOrdered {n : ℕ} {Φ : SchwartzConfig n}
    (hΦ : ∀ x : Fin n → Momentum, ¬ IsStrictlyTimeOrdered x → Φ x = 0) :
    Φ ∈ ZeroAtCoincidences n := by
  intro i j hij x hxy k
  suffices hlt : ∀ (a b : Fin n), a < b → x a = x b → iteratedFDeriv ℝ k (⇑Φ) x = 0 by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h hxy
    · exact hlt j i h hxy.symm
  intro a b hab hxab
  let U : Set (Fin n → Momentum) := { y | y b 0 < y a 0 }
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_apply 0).comp (continuous_apply b))
      ((continuous_apply 0).comp (continuous_apply a))
  have hU_zero : ∀ y ∈ U, iteratedFDeriv ℝ k (⇑Φ) y = 0 := fun y hy => by
    have hev : (⇑Φ : (Fin n → Momentum) → ℂ) =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hy) fun z hz =>
        hΦ z fun hord => not_lt_of_gt hz (hord a b hab)
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]
  let seq : ℕ → Fin n → Momentum := fun m =>
    Function.update x b (x b - euclidTimeVec (1 / ((m : ℝ) + 1)))
  have hseq_mem (m : ℕ) : seq m ∈ U := by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    change seq m b 0 < seq m a 0
    simp only [seq, Function.update_self, Function.update_of_ne hab.ne, Pi.sub_apply,
      euclidTimeVec, Matrix.cons_val_zero, hxab]
    linarith
  have hseq_tend : Tendsto seq atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]; intro r
    by_cases hrb : r = b
    · subst hrb; simp only [seq, Function.update_self]
      have hv : Tendsto (fun m : ℕ => euclidTimeVec (1 / ((m : ℝ) + 1))) atTop (𝓝 (0 : Momentum)) := by
        rw [tendsto_pi_nhds]; intro μ; fin_cases μ
        · exact tendsto_one_div_add_atTop_nhds_zero_nat
        all_goals exact tendsto_const_nhds
      simpa using tendsto_const_nhds.sub hv
    · simp only [seq, Function.update_of_ne hrb]; exact tendsto_const_nhds
  have hcont : Continuous (iteratedFDeriv ℝ k (⇑Φ)) :=
    (Φ.smooth ⊤).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  exact tendsto_nhds_unique ((hcont.tendsto x).comp hseq_tend)
    (tendsto_const_nhds.congr fun m => (hU_zero (seq m) (hseq_mem m)).symm)

/-- The `ℂ`-subspace of Schwartz functions supported in `{x ∈ ℝ^{4n} | 0 < x₀⁰ < x₁⁰ < … < x_{n-1}⁰}`. -/
def OrderedPositiveSupport (n : ℕ) : Submodule ℂ (SchwartzConfig n) where
  carrier := { Φ : SchwartzConfig n | ∀ x : Fin n → Momentum, ¬ IsStrictlyOrderedPos x → Φ x = 0 }
  add_mem' := fun {Φ Ψ} hΦ hΨ x hx => by simp [hΦ x hx, hΨ x hx]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {Φ} hΦ x hx => by simp [hΦ x hx]

theorem orderedPositiveSupport_le_zeroAtCoincidences (n : ℕ) :
    OrderedPositiveSupport n ≤ ZeroAtCoincidences n :=
  fun _ hΦ => mem_zeroAtCoincidences_of_strictlyTimeOrdered fun x hx =>
    hΦ x fun h => hx h.2

/-- Strictly time-ordered positive-time Borchers word: `prodSchwartz w ∈ OrderedPositiveSupport w.length`. -/
def IsOrderedPosWord (w : OSWord) : Prop :=
  prodSchwartz (fun k : Fin w.length => (w[k.1]).1) ∈ OrderedPositiveSupport w.length

/-- Subtype of strictly time-ordered positive-time Borchers words (`0 < t₁ < … < t_k`). -/
abbrev OrderedOSWord : Type := { w : OSWord // IsOrderedPosWord w }

lemma orderedPosWord_nil : IsOrderedPosWord ([] : OSWord) :=
  fun _ hx => absurd ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ hx

lemma orderedPosWord_singleton (f : PosTestFn4D) : IsOrderedPosWord [f] := fun x hx => by
  by_cases hpos : 0 < x 0 0
  · exact absurd ⟨fun i => by fin_cases i; exact hpos,
      fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij.ne⟩ hx
  · push Not at hpos
    change ∏ k : Fin 1, ([f][k.1]).1 (x k) = 0
    simp [f.2 (x 0) hpos]

/-- Empty ordered word (vacuum). -/
def orderedNil : OrderedOSWord := ⟨[], orderedPosWord_nil⟩

/-- Singleton ordered word `[f]` for any `f : PosTestFn4D`. -/
def orderedSingle (f : PosTestFn4D) : OrderedOSWord := ⟨[f], orderedPosWord_singleton f⟩

/-- Shift an ordered word forward in Euclidean time by `t ≥ 0` (preserves strict time ordering). -/
def orderedShiftTime (t : ℝ) (ht : 0 ≤ t) (w : OrderedOSWord) : OrderedOSWord :=
  ⟨w.1.map (posShiftTime t ht), fun x hx => by
    let x' : Fin w.1.length → Momentum :=
      fun k => x (k.cast (List.length_map _).symm) - euclidTimeVec t
    have hprod : prodSchwartz (fun k : Fin (w.1.map (posShiftTime t ht)).length =>
          ((w.1.map (posShiftTime t ht))[k.1]).1) x =
        prodSchwartz (fun k : Fin w.1.length => (w.1[k.1]).1) x' := by
      change (∏ k : Fin (w.1.map (posShiftTime t ht)).length, _) = ∏ k : Fin w.1.length, _
      exact (Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun k => by
        simp only [List.getElem_map, posShiftTime, euclidTransTestFn_apply, x', finCongr_apply]
        rfl)
    rw [hprod]
    exact w.2 x' fun hord => hx ⟨fun i => by
      have hi := hord.1 (i.cast (List.length_map _))
      have hci : Fin.cast (List.length_map _).symm (i.cast (List.length_map _)) = i := Fin.ext rfl
      simp only [x', hci, Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero] at hi
      linarith,
      fun i j hij => by
        have hij' := hord.2 (i.cast (List.length_map _)) (j.cast (List.length_map _)) hij
        have hci : Fin.cast (List.length_map _).symm (i.cast (List.length_map _)) = i := Fin.ext rfl
        have hcj : Fin.cast (List.length_map _).symm (j.cast (List.length_map _)) = j := Fin.ext rfl
        simp only [x', hci, hcj, Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero] at hij'
        linarith⟩⟩

/-- Shift an ordered word in space by `a ∈ ℝ³` (preserves strict time ordering). -/
def orderedShiftSpace (a : Fin 3 → ℝ) (w : OrderedOSWord) : OrderedOSWord :=
  ⟨w.1.map (posShiftSpace a), fun x hx => by
    let x' : Fin w.1.length → Momentum :=
      fun k => x (k.cast (List.length_map _).symm) - euclidSpaceVec a
    have hprod : prodSchwartz (fun k : Fin (w.1.map (posShiftSpace a)).length =>
          ((w.1.map (posShiftSpace a))[k.1]).1) x =
        prodSchwartz (fun k : Fin w.1.length => (w.1[k.1]).1) x' := by
      change (∏ k : Fin (w.1.map (posShiftSpace a)).length, _) = ∏ k : Fin w.1.length, _
      exact (Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun k => by
        simp only [List.getElem_map, posShiftSpace, euclidTransTestFn_apply, x', finCongr_apply]
        rfl)
    rw [hprod]
    exact w.2 x' fun hord => hx ⟨fun i => by
      have hi := hord.1 (i.cast (List.length_map _))
      have hci : Fin.cast (List.length_map _).symm (i.cast (List.length_map _)) = i := Fin.ext rfl
      simpa only [x', hci, Pi.sub_apply, euclidSpaceVec, Matrix.cons_val_zero, sub_zero] using hi,
      fun i j hij => by
        have hij' := hord.2 (i.cast (List.length_map _)) (j.cast (List.length_map _)) hij
        have hci : Fin.cast (List.length_map _).symm (i.cast (List.length_map _)) = i := Fin.ext rfl
        have hcj : Fin.cast (List.length_map _).symm (j.cast (List.length_map _)) = j := Fin.ext rfl
        simpa only [x', hci, hcj, Pi.sub_apply, euclidSpaceVec, Matrix.cons_val_zero, sub_zero] using hij'⟩⟩

/-- For any two strictly time-ordered positive-time words `u, v : OrderedOSWord`, the reflected
concatenation `osWordReflect u ++ v` vanishes outside strictly increasing times, hence lies in
`ZeroAtCoincidences`. -/
theorem orderedReflectAppend_mem_zeroAtCoincidences (u v : OrderedOSWord) :
    prodSchwartz (fun k : Fin (osWordReflect u.1 ++ v.1.map Subtype.val).length =>
      (osWordReflect u.1 ++ v.1.map Subtype.val)[k.1]) ∈
      ZeroAtCoincidences (osWordReflect u.1 ++ v.1.map Subtype.val).length := by
  refine mem_zeroAtCoincidences_of_strictlyTimeOrdered fun x hx => ?_
  have hlen : (osWordReflect u.1 ++ v.1.map Subtype.val).length = u.1.length + v.1.length := by
    simp [osWordReflect]
  let xu : Fin u.1.length → Momentum := fun i =>
    timeReflect4D (x ⟨u.1.length - 1 - i.1, by omega⟩)
  let xv : Fin v.1.length → Momentum := fun j =>
    x ⟨u.1.length + j.1, by omega⟩
  have hprod : prodSchwartz (fun k : Fin (osWordReflect u.1 ++ v.1.map Subtype.val).length =>
        (osWordReflect u.1 ++ v.1.map Subtype.val)[k.1]) x =
      star (prodSchwartz (fun i : Fin u.1.length => (u.1[i.1]).1) xu) *
        prodSchwartz (fun j : Fin v.1.length => (v.1[j.1]).1) xv := by
    change (∏ k : Fin (osWordReflect u.1 ++ v.1.map Subtype.val).length,
        (osWordReflect u.1 ++ v.1.map Subtype.val)[k.1] (x k)) =
      star (∏ i : Fin u.1.length, (u.1[i.1]).1 (xu i)) * (∏ j : Fin v.1.length, (v.1[j.1]).1 (xv j))
    have hreidx : (∏ k : Fin (osWordReflect u.1 ++ v.1.map Subtype.val).length,
          (osWordReflect u.1 ++ v.1.map Subtype.val)[k.1] (x k)) =
        ∏ k : Fin (u.1.length + v.1.length),
          ((osWordReflect u.1 ++ v.1.map Subtype.val)[k.1]'(hlen.symm ▸ k.2)) (x (Fin.cast hlen.symm k)) :=
      Fintype.prod_equiv (finCongr hlen) _ _ fun k => by
        have hc : Fin.cast hlen.symm (finCongr hlen k) = k := Fin.ext rfl
        rw [hc]; rfl
    rw [hreidx, Fin.prod_univ_add, star_prod]
    congr 1
    · let rev : Fin u.1.length ≃ Fin u.1.length :=
        Equiv.ofBijective (fun i : Fin u.1.length => ⟨u.1.length - 1 - i.1, by omega⟩)
          ⟨fun a b h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega),
           fun b => ⟨⟨u.1.length - 1 - b.1, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
      refine Fintype.prod_equiv rev _ _ fun i => ?_
      have hlt : (Fin.castAdd v.1.length i).1 < (osWordReflect u.1).length := by simp [osWordReflect]
      rw [List.getElem_append_left hlt]
      simp only [Fin.val_castAdd, osWordReflect, List.getElem_map, List.getElem_reverse,
        thetaTestFn_apply, rev, xu]
      have hrev : (rev i).1 = u.1.length - 1 - i.1 := rfl
      congr 2; congr 1; congr 1; apply Fin.ext
      change (Fin.castAdd v.1.length i).1 = u.1.length - 1 - (rev i).1
      rw [Fin.val_castAdd, hrev]; omega
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hge : (osWordReflect u.1).length ≤ (Fin.natAdd u.1.length j).1 := by simp [osWordReflect]
      rw [List.getElem_append_right hge]
      simp only [List.getElem_map, xv]
      have hlen_r : (osWordReflect u.1).length = u.1.length := by simp [osWordReflect]
      have h1 : (Fin.natAdd u.1.length j).1 - (osWordReflect u.1).length = j.1 := by
        simp [hlen_r]
      have h2 : Fin.cast hlen.symm (Fin.natAdd u.1.length j) = ⟨u.1.length + j.1, by omega⟩ :=
        Fin.ext (by simp)
      simp only [h1, h2]
  rw [hprod]
  by_cases hu : IsStrictlyOrderedPos xu
  · by_cases hv : IsStrictlyOrderedPos xv
    · exfalso; apply hx; intro a b hab
      by_cases ha : a.1 < u.1.length
      · by_cases hb : b.1 < u.1.length
        · have hord := hu.2 ⟨u.1.length - 1 - b.1, by omega⟩ ⟨u.1.length - 1 - a.1, by omega⟩
            (Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))
          have h1 : xu ⟨u.1.length - 1 - b.1, by omega⟩ 0 = -(x b 0) := by
            simp only [xu, timeReflect4D, Matrix.cons_val_zero]
            congr 2; apply Fin.ext; dsimp; omega
          have h2 : xu ⟨u.1.length - 1 - a.1, by omega⟩ 0 = -(x a 0) := by
            simp only [xu, timeReflect4D, Matrix.cons_val_zero]
            congr 2; apply Fin.ext; dsimp; omega
          linarith
        · have h1 := hu.1 ⟨u.1.length - 1 - a.1, by omega⟩
          have h2 := hv.1 ⟨b.1 - u.1.length, by omega⟩
          have h1' : xu ⟨u.1.length - 1 - a.1, by omega⟩ 0 = -(x a 0) := by
            simp only [xu, timeReflect4D, Matrix.cons_val_zero]
            congr 2; apply Fin.ext; dsimp; omega
          have h2' : xv ⟨b.1 - u.1.length, by omega⟩ 0 = x b 0 := by
            simp only [xv]; congr 2; omega
          linarith
      · have hord := hv.2 ⟨a.1 - u.1.length, by omega⟩ ⟨b.1 - u.1.length, by omega⟩
          (Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))
        have h1' : xv ⟨a.1 - u.1.length, by omega⟩ 0 = x a 0 := by
          simp only [xv]; congr 2; omega
        have h2' : xv ⟨b.1 - u.1.length, by omega⟩ 0 = x b 0 := by
          simp only [xv]; congr 2; omega
        linarith
    · rw [v.2 xv hv, mul_zero]
  · rw [u.2 xu hu, star_zero, zero_mul]

/-- Every strictly time-separated tuple `prodSchwartz f` lies in `ZeroAtCoincidences (m + 1)`. -/
theorem prodSchwartz_mem_zeroAtCoincidences_of_timeSeparated {m : ℕ} {f : Fin (m + 1) → TestFn4D}
    (hf : IsTimeSeparated f) : prodSchwartz f ∈ ZeroAtCoincidences (m + 1) := by
  rcases hf with ⟨δ, hδ, hgap⟩
  refine mem_zeroAtCoincidences_of_strictlyTimeOrdered fun x hx => ?_
  by_contra hne
  have hall : ∀ k : Fin (m + 1), f k (x k) ≠ 0 := fun k hk =>
    hne (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  apply hx; intro i j hij
  have hstep : ∀ d : ℕ, ∀ (a : Fin (m + 1)) (h : a.1 + d < m + 1),
      (d : ℝ) * δ ≤ x ⟨a.1 + d, h⟩ 0 - x a 0 := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a h
      have hprev := ih a (by omega)
      have hk : a.1 + d < m := by omega
      have h1 := hgap ⟨a.1 + d, hk⟩ (x ⟨a.1 + d, by omega⟩) (x ⟨a.1 + (d + 1), h⟩)
        (hall ⟨a.1 + d, by omega⟩) (hall ⟨a.1 + (d + 1), h⟩)
      push_cast; linarith
  have hpos := hstep (j.1 - i.1) i (by have : i.1 < j.1 := hij; omega)
  have hj_eq : (⟨i.1 + (j.1 - i.1), by have : i.1 < j.1 := hij; omega⟩ : Fin (m + 1)) = j :=
    Fin.ext (by have : i.1 < j.1 := hij; dsimp; omega)
  rw [hj_eq] at hpos
  have hd_pos : (0 : ℝ) < ((j.1 - i.1 : ℕ) : ℝ) := by
    have : i.1 < j.1 := hij; exact_mod_cast Nat.sub_pos_of_lt this
  nlinarith

/-- For every `f, g : PosTestFn4D`, `prodSchwartz ![thetaTestFn f.1, g.1] ∈ ZeroAtCoincidences 2`. -/
theorem twoPt_theta_mem_zeroAtCoincidences (f g : PosTestFn4D) :
    prodSchwartz ![thetaTestFn f.1, g.1] ∈ ZeroAtCoincidences 2 := by
  refine mem_zeroAtCoincidences_of_strictlyTimeOrdered fun x hx => ?_
  change ∏ k : Fin 2, (![thetaTestFn f.1, g.1] k) (x k) = 0
  rw [Fin.prod_univ_two]
  by_cases h0 : 0 ≤ x 0 0
  · have hf0 : thetaTestFn f.1 (x 0) = 0 := by
      rw [thetaTestFn_apply, f.2 (timeReflect4D (x 0)) (by simp [timeReflect4D]; linarith), star_zero]
    simp [hf0]
  · by_cases h1 : x 1 0 ≤ 0
    · simp [g.2 (x 1) h1]
    · exfalso; apply hx; intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
      linarith

/-! ### Section 3: Exact 1975 Osterwalder–Schrader Axiom System (`OS1975SchwingerSystem4D`) -/

/-- Evaluation of `S : ∀ n, S0Config n →L[ℂ] ℂ` on a reflected-times-positive ordered pair. -/
def evalOrderedPair (S : ∀ n : ℕ, S0Config n →L[ℂ] ℂ) (u v : OrderedOSWord) : ℂ :=
  S (osWordReflect u.1 ++ v.1.map Subtype.val).length
    ⟨prodSchwartz (fun k : Fin (osWordReflect u.1 ++ v.1.map Subtype.val).length =>
        (osWordReflect u.1 ++ v.1.map Subtype.val)[k.1]),
      orderedReflectAppend_mem_zeroAtCoincidences u v⟩

/-- **Exact 1975 4D Scalar Osterwalder–Schrader Axiom System (`OS1975SchwingerSystem4D`):**
A sequence of `n`-point Euclidean Schwinger tempered distributions `S n : S0Config n →L[ℂ] ℂ`
defined ONLY on the coincidence-free test space `𝒮₀(ℝ^{4n})` (`ZeroAtCoincidences n`) satisfying:
- `(E0)` Temperedness on `S0Config n` and vacuum normalization `S 0 ⟨prodSchwartz Fin.elim0, _⟩ = 1`;
- `(E0')` Linear growth condition: `‖S n ⟨prodSchwartz f, hf⟩‖ ≤ C₁ · C₂^n · (n!)^β · ∑_{p ≤ s·n} ‖prodSchwartz f‖_p`
  with total Schwartz seminorm order `≤ s · n` on `ℝ^{4n}` for one fixed `s : ℕ` independent of `n`;
- `(E1)` Euclidean invariance under `ℝ⁴` translations (`transS0Config`) and proper rotations
  `SO(4)` (`det = 1`, `so4S0Config`);
- `(E2)` Strictly time-ordered reflection positivity on finite linear combinations of
  strictly time-ordered positive-time words (`0 < t₁ < … < t_k`);
- `(E3)` Full `Equiv.Perm (Fin n)` permutation symmetry on `S0Config n`.

Contains zero analytic-continuation, density, pointwise-bound, forward-tube, Hamiltonian, or
boundary-value hypotheses. -/
structure OS1975SchwingerSystem4D where
  S : ∀ n : ℕ, S0Config n →L[ℂ] ℂ
  norm_zero : S 0 ⟨prodSchwartz Fin.elim0, mem_zeroAtCoincidences_zero _⟩ = 1
  linear_growth : ∃ (C₁ C₂ β : ℝ) (s : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ β ∧
    ∀ (n : ℕ) (f : Fin n → TestFn4D) (hf : prodSchwartz f ∈ ZeroAtCoincidences n),
      ‖S n ⟨prodSchwartz f, hf⟩‖ ≤
        C₁ * C₂ ^ n * ((Nat.factorial n : ℝ) ^ β) *
          ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
            SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f)
  trans_inv : ∀ (n : ℕ) (a : Momentum) (Φ : S0Config n),
    S n (transS0Config n a Φ) = S n Φ
  so4_inv : ∀ (n : ℕ) (R : SO4) (Φ : S0Config n),
    S n (so4S0Config n R Φ) = S n Φ
  reflection_positive : ∀ (N : ℕ) (w : Fin N → OrderedOSWord) (c : Fin N → ℂ),
    let Q : ℂ := ∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j * evalOrderedPair S (w i) (w j)
    Q.im = 0 ∧ 0 ≤ Q.re
  perm_inv : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (Φ : S0Config n),
    S n (permS0Config n σ Φ) = S n Φ

/-- **Optional Axiom (E4) — 4D Euclidean Spatial Cluster Property on `𝒮₀(ℝ^{4n})`:** -/
def SatisfiesEuclideanCluster1975 (E : OS1975SchwingerSystem4D) : Prop :=
  ∀ {n₁ n₂ : ℕ} (f₁ : Fin n₁ → TestFn4D) (f₂ : Fin n₂ → TestFn4D)
    (hf₁ : prodSchwartz f₁ ∈ ZeroAtCoincidences n₁)
    (hf₂ : prodSchwartz f₂ ∈ ZeroAtCoincidences n₂)
    (v : Fin 3 → ℝ), IsUnitSpatialVec v →
    (hsep : ∀ r : ℝ, prodSchwartz (Fin.append f₁
      (fun j => euclidTransTestFn (spatialShift r v) (f₂ j))) ∈ ZeroAtCoincidences (n₁ + n₂)) →
    Tendsto (fun r : ℝ =>
      E.S (n₁ + n₂) ⟨prodSchwartz (Fin.append f₁
        (fun j => euclidTransTestFn (spatialShift r v) (f₂ j))), hsep r⟩)
      atTop (𝓝 (E.S n₁ ⟨prodSchwartz f₁, hf₁⟩ * E.S n₂ ⟨prodSchwartz f₂, hf₂⟩))

/-- Evaluate `S : ∀ n, S0Config n →L[ℂ] ℂ` on a list of test functions with `prodSchwartz ∈ 𝒮₀`. -/
def evalS0List (S : ∀ n : ℕ, S0Config n →L[ℂ] ℂ) (w : List TestFn4D)
    (hw : prodSchwartz (fun k : Fin w.length => w[k.1]) ∈ ZeroAtCoincidences w.length) : ℂ :=
  S w.length ⟨prodSchwartz (fun k : Fin w.length => w[k.1]), hw⟩

lemma evalS0List_eq_of_len_eq (S : ∀ n : ℕ, S0Config n →L[ℂ] ℂ) {n m : ℕ}
    (h : n = m) (f₁ : Fin n → TestFn4D) (f₂ : Fin m → TestFn4D)
    (hf₁ : prodSchwartz f₁ ∈ ZeroAtCoincidences n)
    (hf₂ : prodSchwartz f₂ ∈ ZeroAtCoincidences m)
    (hf : ∀ i : Fin n, f₁ i = f₂ (i.cast h)) :
    S n ⟨prodSchwartz f₁, hf₁⟩ = S m ⟨prodSchwartz f₂, hf₂⟩ := by
  subst h
  have hfeq : f₁ = f₂ := funext fun i => by simpa using hf i
  subst hfeq; rfl

lemma OS1975SchwingerSystem4D.evalOrderedPair_nil (E : OS1975SchwingerSystem4D) :
    evalOrderedPair E.S orderedNil orderedNil = 1 := by
  unfold evalOrderedPair
  have h := evalS0List_eq_of_len_eq E.S rfl _ Fin.elim0
    (orderedReflectAppend_mem_zeroAtCoincidences orderedNil orderedNil)
    (mem_zeroAtCoincidences_zero _) fun i => Fin.elim0 i
  exact h.trans E.norm_zero

lemma OS1975SchwingerSystem4D.evalS0List_trans (E : OS1975SchwingerSystem4D)
    (a : Momentum) (w : List TestFn4D)
    (hw : prodSchwartz (fun k : Fin w.length => w[k.1]) ∈ ZeroAtCoincidences w.length)
    (hw' : prodSchwartz (fun k : Fin (w.map (euclidTransTestFn a)).length =>
      (w.map (euclidTransTestFn a))[k.1]) ∈ ZeroAtCoincidences (w.map (euclidTransTestFn a)).length) :
    evalS0List E.S (w.map (euclidTransTestFn a)) hw' = evalS0List E.S w hw := by
  unfold evalS0List
  have hlen : (w.map (euclidTransTestFn a)).length = w.length := List.length_map _
  have hprod : prodSchwartz (fun k : Fin w.length => euclidTransTestFn a w[k.1]) =
      transConfigSchwartz w.length a (prodSchwartz fun k : Fin w.length => w[k.1]) := by
    ext x
    change ∏ k : Fin w.length, euclidTransTestFn a w[k.1] (x k) =
      ∏ k : Fin w.length, w[k.1] (x k - a)
    exact Finset.prod_congr rfl fun k _ => euclidTransTestFn_apply a w[k.1] (x k)
  have hmem : prodSchwartz (fun k : Fin w.length => euclidTransTestFn a w[k.1]) ∈ ZeroAtCoincidences w.length := by
    rw [hprod]; exact transConfigSchwartz_mem_zeroAtCoincidences a hw
  rw [evalS0List_eq_of_len_eq E.S hlen _ (fun k : Fin w.length => euclidTransTestFn a w[k.1]) hw' hmem
    (fun i => by simp)]
  have hsub : (⟨prodSchwartz (fun k : Fin w.length => euclidTransTestFn a w[k.1]), hmem⟩ : S0Config w.length) =
      transS0Config w.length a ⟨prodSchwartz (fun k : Fin w.length => w[k.1]), hw⟩ :=
    Subtype.ext hprod
  rw [hsub, E.trans_inv]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
