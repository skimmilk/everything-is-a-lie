/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.FiniteTempSUNTorus
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaAdjacency
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerClusterExpansion
import SymmetryPhysics.LatticeGauge.SUN.D4Polymer

/-!
# Polymorphic `SU(N)` Small-`β` Polymer Algebra, Active-Link Haar Factorization, and Boundary Splitting

Provides the algebraic and measure-theoretic core of the small-`β` `CompactSU N` polymer expansion:
1. **Explicit `N`- and `N_τ`-Independent Strong-Coupling Threshold (`sunBetaConf`, `sunQConf`,
   `sunDecayRateLowerBound`):** `sunBetaConf = log(1 + 1 / 2^36) / 2`, with `N_τ`-linear
   correlation decay-rate lower bound `sunDecayRateLowerBound Nτ β = N_τ (-log (sunQConf β)) > 0`.
2. **Product Haar Factorization on Arbitrary Active Link Sets (`integral_prod_disjoint_E`):**
   exact factorization of Haar integrals over link-disjoint plaquette polymers.
3. **Exact Component-Splitting Bijection (`sum_powerset_eq_bdry_polymerZ`):**
   splits `∑_{S ⊆ P} w(S)` into boundary clusters `C₀ ∈ sunBdryClusters nbrs P PF` times the
   excluded polymer partition function `polymerZ (sunIncompat nbrs) z (Λ \ excl(PF, C₀))`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Real

noncomputable section

/-! ### 1. Strong-Coupling Threshold `sunBetaConf` and Decay-Rate Lower Bound -/

/-- `N`- and `N_τ`-independent small-coupling threshold `log(1 + 1 / 2^36) / 2`. -/
def sunBetaConf : ℝ := Real.log (1 + 1 / (2 ^ 36 : ℝ)) / 2

/-- Small-coupling geometric contraction factor `2^25 · (exp(2 β) - 1)`. -/
def sunQConf (β : ℝ) : ℝ := (2 ^ 25 : ℝ) * (Real.exp (2 * β) - 1)

/-- Explicit `N_τ`-linear lower bound on the Polyakov-loop correlation decay rate:
`m_conf(β, N_τ) = N_τ · (-log(sunQConf β)) > 0` for `0 < β ≤ sunBetaConf`. -/
def sunDecayRateLowerBound (Nτ : ℕ) (β : ℝ) : ℝ := (Nτ : ℝ) * (-Real.log (sunQConf β))

lemma sunBetaConf_pos : 0 < sunBetaConf :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

lemma exp_two_mul_sub_one_le_of_le_sunBetaConf {β : ℝ} (hβ : β ≤ sunBetaConf) :
    Real.exp (2 * β) - 1 ≤ 1 / (2 ^ 36 : ℝ) := by
  have h1 : 2 * β ≤ Real.log (1 + 1 / (2 ^ 36 : ℝ)) := by unfold sunBetaConf at hβ; linarith
  have h2 : Real.exp (2 * β) ≤ 1 + 1 / (2 ^ 36 : ℝ) := by
    calc Real.exp (2 * β) ≤ Real.exp (Real.log (1 + 1 / (2 ^ 36 : ℝ))) := Real.exp_le_exp.mpr h1
      _ = 1 + 1 / (2 ^ 36 : ℝ) := Real.exp_log (by norm_num)
  linarith

lemma sunQConf_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ sunQConf β := by
  unfold sunQConf
  have h1 : (1 : ℝ) ≤ Real.exp (2 * β) := by simpa using Real.exp_le_exp.mpr (by linarith : (0 : ℝ) ≤ 2 * β)
  nlinarith

lemma sunQConf_pos {β : ℝ} (hβ : 0 < β) : 0 < sunQConf β := by
  unfold sunQConf
  have h1 : (1 : ℝ) < Real.exp (2 * β) := by simpa using Real.exp_lt_exp.mpr (by linarith : (0 : ℝ) < 2 * β)
  nlinarith

lemma sunQConf_le_of_le_sunBetaConf {β : ℝ} (hβ : β ≤ sunBetaConf) :
    sunQConf β ≤ 1 / (2 ^ 11 : ℝ) := by
  unfold sunQConf
  have h := exp_two_mul_sub_one_le_of_le_sunBetaConf hβ
  have hpow : (2 ^ 25 : ℝ) * (1 / (2 ^ 36 : ℝ)) = 1 / (2 ^ 11 : ℝ) := by norm_num
  nlinarith

lemma sunDecayRateLowerBound_pos {Nτ : ℕ} [NeZero Nτ] {β : ℝ} (h0 : 0 < β) (h1 : β ≤ sunBetaConf) :
    0 < sunDecayRateLowerBound Nτ β := by
  unfold sunDecayRateLowerBound
  have hNτ : (0 : ℝ) < (Nτ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Nτ))
  have hq0 : 0 < sunQConf β := sunQConf_pos h0
  have hq1 : sunQConf β < 1 := lt_of_le_of_lt (sunQConf_le_of_le_sunBetaConf h1) (by norm_num)
  exact mul_pos hNτ (neg_pos.mpr (Real.log_neg hq0 hq1))

lemma sunQConf_pow_eq_exp_neg_decayRate {Nτ : ℕ} {β : ℝ} (h0 : 0 < β) (d : ℕ) :
    (sunQConf β) ^ (Nτ * d) = Real.exp (-sunDecayRateLowerBound Nτ β * (d : ℝ)) := by
  have hq0 : 0 < sunQConf β := sunQConf_pos h0
  rw [← Real.exp_log (pow_pos hq0 (Nτ * d)), Real.log_pow, Nat.cast_mul]
  congr 1; unfold sunDecayRateLowerBound; ring

/-! ### 2. Product Haar Factorization on Arbitrary Active Link Subsets `E` -/

section ActiveLinkHaar
variable {Link : Type*} [DecidableEq Link] {N : ℕ}

/-- Product Haar probability measure on configurations supported on a finite active link set `E`. -/
def μActiveLinks (N : ℕ) (E : Finset Link) : Measure ({ e : Link // e ∈ E } → CompactSU N) :=
  Measure.pi fun _ => suNHaarMeasure N

instance instIsProbμActiveLinks (N : ℕ) (E : Finset Link) : IsProbabilityMeasure (μActiveLinks N E) := by
  unfold μActiveLinks; infer_instance

/-- Exact product Haar factorization for functions depending on complementary subsets of `E`. -/
theorem integral_mul_of_disjoint_E {𝕜 : Type*} [RCLike 𝕜] (E S : Finset Link)
    {f g : ({ e : Link // e ∈ E } → CompactSU N) → 𝕜}
    (hf : ∀ U V, (∀ e : { l : Link // l ∈ E }, e.1 ∈ S → U e = V e) → f U = f V)
    (hg : ∀ U V, (∀ e : { l : Link // l ∈ E }, e.1 ∉ S → U e = V e) → g U = g V) :
    ∫ U, f U * g U ∂(μActiveLinks N E) =
      (∫ U, f U ∂(μActiveLinks N E)) * (∫ U, g U ∂(μActiveLinks N E)) := by
  let p : { e : Link // e ∈ E } → Prop := fun e => e.1 ∈ S
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : { e : Link // e ∈ E } => CompactSU N) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : { e : Link // e ∈ E } => suNHaarMeasure N) p
  let f₁ : (Subtype p → CompactSU N) → 𝕜 := fun u => f (eqv.symm (u, fun _ => 1))
  let g₂ : ({ i : { e : Link // e ∈ E } // ¬ p i } → CompactSU N) → 𝕜 := fun v => g (eqv.symm (fun _ => 1, v))
  have hf_eq : ∀ U, f U = f₁ (eqv U).1 := fun U => hf U _ fun l hl => by
    have h := congrFun (eqv.symm_apply_apply U) l
    simp only [eqv, MeasurableEquiv.piEquivPiSubtypeProd_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos (show p l from hl)] at h ⊢
  have hg_eq : ∀ U, g U = g₂ (eqv U).2 := fun U => hg U _ fun l hl => by
    have h := congrFun (eqv.symm_apply_apply U) l
    simp only [eqv, MeasurableEquiv.piEquivPiSubtypeProd_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg (show ¬ p l from hl)] at h ⊢
  have hfg := hmp.integral_comp' (g := fun z => f₁ z.1 * g₂ z.2); rw [integral_prod_mul] at hfg
  have hfI := hmp.integral_comp' (g := fun z => f₁ z.1 * (fun _ => (1 : 𝕜)) z.2)
  rw [integral_prod_mul f₁ (fun _ => (1 : 𝕜))] at hfI
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hfI
  have hgI := hmp.integral_comp' (g := fun z => (fun _ => (1 : 𝕜)) z.1 * g₂ z.2)
  rw [integral_prod_mul (fun _ => (1 : 𝕜)) g₂] at hgI
  simp only [integral_const, probReal_univ, one_smul, one_mul] at hgI
  have h1 : ∫ U, f U * g U ∂(μActiveLinks N E) =
      ∫ x, f₁ (eqv x).1 * g₂ (eqv x).2 ∂(Measure.pi fun _ => suNHaarMeasure N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hf_eq U, hg_eq U])
  have h2 : ∫ U, f U ∂(μActiveLinks N E) =
      ∫ x, f₁ (eqv x).1 ∂(Measure.pi fun _ => suNHaarMeasure N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => hf_eq U)
  have h3 : ∫ U, g U ∂(μActiveLinks N E) =
      ∫ x, g₂ (eqv x).2 ∂(Measure.pi fun _ => suNHaarMeasure N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => hg_eq U)
  rw [h1, hfg, h2, hfI, h3, hgI]

/-- Iterated product Haar factorization over pairwise link-disjoint supports in `E`. -/
theorem integral_prod_disjoint_E {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [DecidableEq ι]
    (E : Finset Link) (Γ : Finset ι) (S : ι → Finset Link)
    (F : ι → ({ e : Link // e ∈ E } → CompactSU N) → 𝕜)
    (hDep : ∀ i ∈ Γ, ∀ U V, (∀ e : { l : Link // l ∈ E }, e.1 ∈ S i → U e = V e) → F i U = F i V)
    (hDisj : ∀ i ∈ Γ, ∀ j ∈ Γ, i ≠ j → Disjoint (S i) (S j)) :
    ∫ U, (∏ i ∈ Γ, F i U) ∂(μActiveLinks N E) = ∏ i ∈ Γ, ∫ U, F i U ∂(μActiveLinks N E) := by
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a Γ ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [integral_mul_of_disjoint_E E (S a) (hDep a (Finset.mem_insert_self a Γ)) fun U V hUV =>
      Finset.prod_congr rfl fun j hj => hDep j (Finset.mem_insert_of_mem hj) U V fun e he =>
        hUV e (Finset.disjoint_right.mp (hDisj a (Finset.mem_insert_self a Γ) j
          (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))) he),
      ih (fun i hi => hDep i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj => hDisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

end ActiveLinkHaar

/-! ### 3. Abstract Graph Polymer Decomposition and Boundary-Cluster Bijection -/

section GraphPolymers
variable {Plaq : Type*} [DecidableEq Plaq]

/-- Connectedness of a finite plaquette set `γ` in the graph `nbrs`. -/
def IsPlaqConn (nbrs : Plaq → Finset Plaq) (γ : Finset Plaq) : Prop :=
  ∀ p ∈ γ, ∀ q ∈ γ, Relation.ReflTransGen (adjIn nbrs γ) p q

/-- Nonempty `nbrs`-connected plaquette polymers contained in `P`. -/
def sunPolymers (nbrs : Plaq → Finset Plaq) (P : Finset Plaq) : Finset (Finset Plaq) := by
  classical exact P.powerset.filter fun γ => γ.Nonempty ∧ IsPlaqConn nbrs γ

/-- Reflexive, symmetric polymer incompatibility: equal, intersecting, or `nbrs`-adjacent. -/
def sunIncompat (nbrs : Plaq → Finset Plaq) (γ₁ γ₂ : Finset Plaq) : Prop :=
  γ₁ = γ₂ ∨ ∃ p ∈ γ₁, ∃ q ∈ γ₂, p = q ∨ q ∈ nbrs p

omit [DecidableEq Plaq] in
lemma sunIncompat_refl (nbrs : Plaq → Finset Plaq) (γ : Finset Plaq) :
    sunIncompat nbrs γ γ := Or.inl rfl

omit [DecidableEq Plaq] in
lemma sunIncompat_symm {nbrs : Plaq → Finset Plaq}
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) {γ₁ γ₂ : Finset Plaq} :
    sunIncompat nbrs γ₁ γ₂ → sunIncompat nbrs γ₂ γ₁ := by
  rintro (rfl | ⟨p, hp, q, hq, h | h⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨q, hq, p, hp, Or.inl h.symm⟩
  · exact Or.inr ⟨q, hq, p, hp, Or.inr ((hSymm p q).mp h)⟩

/-- `nbrs`-connected component of `p` inside `S`. -/
def plaqComp (nbrs : Plaq → Finset Plaq) (S : Finset Plaq) (p : Plaq) : Finset Plaq := by
  classical exact S.filter fun q => Relation.ReflTransGen (adjIn nbrs S) p q

omit [DecidableEq Plaq] in
private lemma adjIn_symm {nbrs : Plaq → Finset Plaq} (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    {S : Finset Plaq} {a b : Plaq} (h : adjIn nbrs S a b) : adjIn nbrs S b a :=
  ⟨h.2.1, h.1, (hSymm a b).mp h.2.2⟩

omit [DecidableEq Plaq] in
private lemma rtg_symm {nbrs : Plaq → Finset Plaq} (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    {S : Finset Plaq} {a b : Plaq} (h : Relation.ReflTransGen (adjIn nbrs S) a b) :
    Relation.ReflTransGen (adjIn nbrs S) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (adjIn_symm hSymm hbc)).trans ih

omit [DecidableEq Plaq] in
private lemma rtg_mono_subset {nbrs : Plaq → Finset Plaq} {A B : Finset Plaq} (hAB : A ⊆ B)
    {a b : Plaq} (h : Relation.ReflTransGen (adjIn nbrs A) a b) :
    Relation.ReflTransGen (adjIn nbrs B) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail ⟨hAB hxy.1, hAB hxy.2.1, hxy.2.2⟩

omit [DecidableEq Plaq] in
lemma mem_plaqComp_iff (nbrs : Plaq → Finset Plaq) {S : Finset Plaq} {p q : Plaq} :
    q ∈ plaqComp nbrs S p ↔ q ∈ S ∧ Relation.ReflTransGen (adjIn nbrs S) p q := by
  classical simp [plaqComp]

omit [DecidableEq Plaq] in
lemma plaqComp_eq_of_mem {nbrs : Plaq → Finset Plaq} (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    {S : Finset Plaq} {p q : Plaq} (hq : q ∈ plaqComp nbrs S p) :
    plaqComp nbrs S q = plaqComp nbrs S p := by
  ext r; simp only [mem_plaqComp_iff]
  have hpq := (mem_plaqComp_iff nbrs).mp hq
  exact ⟨fun ⟨hr, hqr⟩ => ⟨hr, hpq.2.trans hqr⟩,
    fun ⟨hr, hpr⟩ => ⟨hr, (rtg_symm hSymm hpq.2).trans hpr⟩⟩

/-- Boundary clusters `C₀ ⊆ P` whose every plaquette is reachable in `C₀` from `PF`. -/
def sunBdryClusters (nbrs : Plaq → Finset Plaq) (P PF : Finset Plaq) : Finset (Finset Plaq) := by
  classical
  exact P.powerset.filter fun C₀ =>
    ∀ q ∈ C₀, ∃ p ∈ C₀, p ∈ PF ∧ Relation.ReflTransGen (adjIn nbrs C₀) p q

/-- Polymers in `sunPolymers nbrs P` touching `PF` or incompatible with `C₀`. -/
def sunExclPolys (nbrs : Plaq → Finset Plaq) (P PF C₀ : Finset Plaq) : Finset (Finset Plaq) := by
  classical
  exact (sunPolymers nbrs P).filter fun γ =>
    (∃ p ∈ γ, p ∈ PF) ∨ ∃ p ∈ γ, ∃ q ∈ C₀, p = q ∨ q ∈ nbrs p

/-- Component set `S.image (plaqComp nbrs S)`. -/
def plaqComps (nbrs : Plaq → Finset Plaq) (S : Finset Plaq) : Finset (Finset Plaq) :=
  S.image (plaqComp nbrs S)

lemma plaqComps_biUnion {nbrs : Plaq → Finset Plaq} (S : Finset Plaq) :
    (plaqComps nbrs S).biUnion id = S := by
  ext p; simp only [Finset.mem_biUnion, plaqComps, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨γ, ⟨q, _, rfl⟩, hp⟩; exact ((mem_plaqComp_iff nbrs).mp hp).1
  · intro hp; exact ⟨plaqComp nbrs S p, ⟨p, hp, rfl⟩, (mem_plaqComp_iff nbrs).mpr ⟨hp, .refl⟩⟩

omit [DecidableEq Plaq] in
lemma plaqComp_isConn {nbrs : Plaq → Finset Plaq} (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    {S : Finset Plaq} {p₀ : Plaq} : IsPlaqConn nbrs (plaqComp nbrs S p₀) := by
  intro a ha b hb
  have ha' := (mem_plaqComp_iff nbrs).mp ha; have hb' := (mem_plaqComp_iff nbrs).mp hb
  have hab : Relation.ReflTransGen (adjIn nbrs S) a b := (rtg_symm hSymm ha'.2).trans hb'.2
  have hlift : ∀ {x}, Relation.ReflTransGen (adjIn nbrs S) a x →
      Relation.ReflTransGen (adjIn nbrs (plaqComp nbrs S p₀)) a x := by
    intro x hP; induction hP with
    | refl => exact .refl
    | @tail u v hu huv ih =>
      exact ih.tail ⟨(mem_plaqComp_iff nbrs).mpr ⟨huv.1, ha'.2.trans hu⟩,
        (mem_plaqComp_iff nbrs).mpr ⟨huv.2.1, (ha'.2.trans hu).tail huv⟩, huv.2.2⟩
  exact hlift hab

open scoped Classical in
lemma plaqComps_mem_compat {nbrs : Plaq → Finset Plaq} (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    {P S : Finset Plaq} (hSP : S ⊆ P) :
    plaqComps nbrs S ∈ (sunPolymers nbrs P).powerset.filter (IsCompatible (sunIncompat nbrs)) := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, ?_⟩
  · rcases Finset.mem_image.mp hγ with ⟨p, hp, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun q hq => hSP ((mem_plaqComp_iff nbrs).mp hq).1,
      ⟨p, (mem_plaqComp_iff nbrs).mpr ⟨hp, .refl⟩⟩, plaqComp_isConn hSymm⟩
  · intro γ₁ hγ₁ γ₂ hγ₂ hne hInc
    rcases hInc with rfl | ⟨a, ha, b, hb, h⟩
    · exact hne rfl
    · rcases Finset.mem_image.mp hγ₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hγ₂ with ⟨p₂, hp₂, rfl⟩
      rcases h with rfl | hab
      · exact hne ((plaqComp_eq_of_mem hSymm ha).symm.trans (plaqComp_eq_of_mem hSymm hb))
      · have ha' := (mem_plaqComp_iff nbrs).mp ha; have hb' := (mem_plaqComp_iff nbrs).mp hb
        have h12 : p₂ ∈ plaqComp nbrs S p₁ := (mem_plaqComp_iff nbrs).mpr
          ⟨hp₂, (ha'.2.tail ⟨ha'.1, hb'.1, hab⟩).trans (rtg_symm hSymm hb'.2)⟩
        exact hne (plaqComp_eq_of_mem hSymm h12).symm

open scoped Classical in
/-- Exact bijection splitting `S ⊆ P` into boundary cluster `C₀ ∈ sunBdryClusters nbrs P PF`
and compatible outer polymer family `Γ ⊆ sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀`. -/
theorem sum_powerset_eq_bdry_polymerZ {nbrs : Plaq → Finset Plaq}
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) (P PF : Finset Plaq)
    (w : Finset Plaq → ℂ) (z : Finset Plaq → ℂ)
    (hFac : ∀ C₀ ∈ sunBdryClusters nbrs P PF,
      ∀ Γ ∈ (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀).powerset.filter (IsCompatible (sunIncompat nbrs)),
        w (C₀ ∪ Γ.biUnion id) = w C₀ * ∏ γ ∈ Γ, z γ) :
    ∑ S ∈ P.powerset, w S =
      ∑ C₀ ∈ sunBdryClusters nbrs P PF,
        w C₀ * polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀) := by
  classical
  let T := (sunBdryClusters nbrs P PF).sigma fun C₀ =>
    (sunPolymers nbrs P \ sunExclPolys nbrs P PF C₀).powerset.filter (IsCompatible (sunIncompat nbrs))
  have hL : ∑ S ∈ P.powerset, w S = ∑ x ∈ T, w (x.1 ∪ x.2.biUnion id) := by
    refine Finset.sum_nbij'
      (fun S =>
        let C₀ := ((plaqComps nbrs S).filter fun γ => ∃ p ∈ γ, p ∈ PF).biUnion id
        let Γ := (plaqComps nbrs S).filter fun γ => ¬ ∃ p ∈ γ, p ∈ PF
        ⟨C₀, Γ⟩)
      (fun x => x.1 ∪ x.2.biUnion id) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have hSP := Finset.mem_powerset.mp hS
      have hAll := plaqComps_mem_compat hSymm hSP
      rcases Finset.mem_filter.mp hAll with ⟨hSubAll, hCompatAll⟩
      set Γ_in := (plaqComps nbrs S).filter fun γ => ∃ p ∈ γ, p ∈ PF
      set C₀ := Γ_in.biUnion id
      have hC₀_mem : C₀ ∈ sunBdryClusters nbrs P PF := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun q hq => ?_, fun q hq => ?_⟩
        · rcases Finset.mem_biUnion.mp hq with ⟨γ, hγ, hqγ⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hγ).1 with ⟨p, _, rfl⟩
          exact hSP ((mem_plaqComp_iff nbrs).mp hqγ).1
        · rcases Finset.mem_biUnion.mp hq with ⟨γ, hγ, hqγ⟩
          rcases Finset.mem_filter.mp hγ with ⟨hγC, p, hpγ, hpPF⟩
          have hγConn := (Finset.mem_filter.mp ((Finset.mem_powerset.mp hSubAll) hγC)).2.2
          exact ⟨p, Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩, hpPF,
            rtg_mono_subset (fun r hr => Finset.mem_biUnion.mpr ⟨γ, hγ, hr⟩) (hγConn p hpγ q hqγ)⟩
      refine Finset.mem_sigma.mpr ⟨hC₀_mem, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, ?_⟩⟩
      · rcases Finset.mem_filter.mp hγ with ⟨hγC, hNoPF⟩
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hSubAll) hγC, fun hEx => ?_⟩
        rcases (Finset.mem_filter.mp hEx).2 with hHit | ⟨a, haγ, b, hbC₀, hab⟩
        · exact hNoPF hHit
        · rcases Finset.mem_biUnion.mp hbC₀ with ⟨γ', hγ', hbγ'⟩
          have hne : γ ≠ γ' := fun hEq => hNoPF (hEq ▸ (Finset.mem_filter.mp hγ').2)
          exact hCompatAll γ hγC γ' (Finset.mem_filter.mp hγ').1 hne (Or.inr ⟨a, haγ, b, hbγ', hab⟩)
      · intro γ₁ h₁ γ₂ h₂ hne
        exact hCompatAll γ₁ (Finset.mem_filter.mp h₁).1 γ₂ (Finset.mem_filter.mp h₂).1 hne
    · intro ⟨C₀, Γ⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩
      refine Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hC₀).1) ?_)
      intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩
      have hγP := (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1) hγ)).1
      exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hγP).1) hpγ
    · intro S _
      dsimp only; rw [← Finset.union_biUnion]
      have hU : ((plaqComps nbrs S).filter fun γ => ∃ p ∈ γ, p ∈ PF) ∪
          ((plaqComps nbrs S).filter fun γ => ¬ ∃ p ∈ γ, p ∈ PF) = plaqComps nbrs S := by
        ext γ; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : ∃ p ∈ γ, p ∈ PF <;> simp [h]
      rw [hU, plaqComps_biUnion]
    · intro ⟨C₀, Γ⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩
      set S := C₀ ∪ Γ.biUnion id
      have hΓP : Γ ⊆ sunPolymers nbrs P := (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1).trans Finset.sdiff_subset
      have hCompatΓ := (Finset.mem_filter.mp hΓ).2
      have hNoCross : ∀ a ∈ C₀, ∀ b ∈ Γ.biUnion id, a ≠ b ∧ b ∉ nbrs a := by
        intro a ha b hb
        rcases Finset.mem_biUnion.mp hb with ⟨γ, hγ, hbγ⟩
        have hNotEx := (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1) hγ)).2
        exact ⟨fun hEq => hNotEx (Finset.mem_filter.mpr ⟨hΓP hγ, Or.inr ⟨b, hbγ, a, ha, Or.inl hEq.symm⟩⟩),
          fun hAdj => hNotEx (Finset.mem_filter.mpr ⟨hΓP hγ, Or.inr ⟨b, hbγ, a, ha, Or.inr ((hSymm a b).mp hAdj)⟩⟩)⟩
      have hCompC₀ : ∀ p ∈ C₀, plaqComp nbrs S p ⊆ C₀ := fun p hp q hq => by
        have hStay : ∀ {x}, Relation.ReflTransGen (adjIn nbrs S) p x → x ∈ C₀ := by
          intro x hP; induction hP with
          | refl => exact hp
          | @tail u v _ huv ih =>
            rcases Finset.mem_union.mp huv.2.1 with hv | hv
            · exact hv
            · exact ((hNoCross u ih v hv).2 huv.2.2).elim
        exact hStay ((mem_plaqComp_iff nbrs).mp hq).2
      have hCompΓ : ∀ γ ∈ Γ, ∀ p ∈ γ, plaqComp nbrs S p = γ := fun γ hγ p hp => by
        have hγInfo := (Finset.mem_filter.mp (hΓP hγ)).2
        ext q; simp only [mem_plaqComp_iff]
        constructor
        · rintro ⟨_, hPath⟩
          have hStay : ∀ {x}, Relation.ReflTransGen (adjIn nbrs S) p x → x ∈ γ := by
            intro x hP; induction hP with
            | refl => exact hp
            | @tail u v _ huv ih =>
              rcases Finset.mem_union.mp huv.2.1 with hvC | hvΓ
              · exact ((hNoCross v hvC u (Finset.mem_biUnion.mpr ⟨γ, hγ, ih⟩)).2 ((hSymm u v).mp huv.2.2)).elim
              · rcases Finset.mem_biUnion.mp hvΓ with ⟨γ', hγ', hvγ'⟩
                by_cases hEq : γ = γ'
                · exact hEq ▸ hvγ'
                · exact (hCompatΓ γ hγ γ' hγ' hEq (Or.inr ⟨u, ih, v, hvγ', Or.inr huv.2.2⟩)).elim
          exact hStay hPath
        · intro hq
          exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨γ, hγ, hq⟩),
            rtg_mono_subset (fun r hr => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨γ, hγ, hr⟩))
              (hγInfo.2 p hp q hq)⟩
      have hNoPFΓ : ∀ γ ∈ Γ, ¬ ∃ p ∈ γ, p ∈ PF := fun γ hγ hHit =>
        (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1) hγ)).2
          (Finset.mem_filter.mpr ⟨hΓP hγ, Or.inl hHit⟩)
      have hPF_C₀ : ∀ p ∈ C₀, ∃ q ∈ plaqComp nbrs S p, q ∈ PF := fun p hp => by
        rcases (Finset.mem_filter.mp hC₀).2 p hp with ⟨q, hqC, hqPF, hqp⟩
        exact ⟨q, (mem_plaqComp_iff nbrs).mpr ⟨Finset.mem_union_left _ hqC,
          rtg_symm hSymm (rtg_mono_subset Finset.subset_union_left hqp)⟩, hqPF⟩
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, plaqComps, Finset.mem_image, id_eq]
        constructor
        · rintro ⟨γ, ⟨⟨r, hrS, rfl⟩, hHit⟩, hp⟩
          rcases Finset.mem_union.mp hrS with hrC | hrΓ
          · exact hCompC₀ r hrC hp
          · rcases Finset.mem_biUnion.mp hrΓ with ⟨γ', hγ', hrγ'⟩
            rw [hCompΓ γ' hγ' r hrγ'] at hHit; exact (hNoPFΓ γ' hγ' hHit).elim
        · intro hp
          exact ⟨plaqComp nbrs S p, ⟨⟨p, Finset.mem_union_left _ hp, rfl⟩, hPF_C₀ p hp⟩,
            (mem_plaqComp_iff nbrs).mpr ⟨Finset.mem_union_left _ hp, .refl⟩⟩
      · ext γ; simp only [Finset.mem_filter, plaqComps, Finset.mem_image]
        constructor
        · rintro ⟨⟨r, hrS, rfl⟩, hNoHit⟩
          rcases Finset.mem_union.mp hrS with hrC | hrΓ
          · exact (hNoHit (hPF_C₀ r hrC)).elim
          · rcases Finset.mem_biUnion.mp hrΓ with ⟨γ', hγ', hrγ'⟩
            rwa [hCompΓ γ' hγ' r hrγ']
        · intro hγ
          rcases (Finset.mem_filter.mp (hΓP hγ)).2.1 with ⟨p, hp⟩
          exact ⟨⟨p, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨γ, hγ, hp⟩),
            hCompΓ γ hγ p hp⟩, hNoPFΓ γ hγ⟩
    · intro S _
      dsimp only; congr 1
      rw [← Finset.union_biUnion]
      have hU : ((plaqComps nbrs S).filter fun γ => ∃ p ∈ γ, p ∈ PF) ∪
          ((plaqComps nbrs S).filter fun γ => ¬ ∃ p ∈ γ, p ∈ PF) = plaqComps nbrs S := by
        ext γ; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : ∃ p ∈ γ, p ∈ PF <;> simp [h]
      rw [hU, plaqComps_biUnion]
  rw [hL, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
  unfold polymerZ; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun Γ hΓ => hFac C₀ hC₀ Γ hΓ

open scoped Classical in
/-- Special case `PF = ∅`: exact polymer-Z expansion `∑_{S ⊆ P} w(S) = polymerZ ...`. -/
theorem sum_powerset_eq_polymerZ {nbrs : Plaq → Finset Plaq}
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) (P : Finset Plaq)
    (w : Finset Plaq → ℂ) (z : Finset Plaq → ℂ) (hw0 : w ∅ = 1)
    (hFac : ∀ Γ ∈ (sunPolymers nbrs P).powerset.filter (IsCompatible (sunIncompat nbrs)),
      w (Γ.biUnion id) = ∏ γ ∈ Γ, z γ) :
    ∑ S ∈ P.powerset, w S = polymerZ (sunIncompat nbrs) z (sunPolymers nbrs P) := by
  classical
  have hBdry : sunBdryClusters nbrs P ∅ = {∅} := by
    ext C₀; simp only [sunBdryClusters, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩; exact Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
        rcases h q hq with ⟨_, _, hp, _⟩; exact Finset.notMem_empty _ hp
    · rintro rfl; exact ⟨Finset.empty_subset _, fun q hq => (Finset.notMem_empty q hq).elim⟩
  have hExcl : sunExclPolys nbrs P ∅ ∅ = ∅ := by
    ext γ; simp [sunExclPolys]
  have h := sum_powerset_eq_bdry_polymerZ hSymm P ∅ w z fun C₀ hC₀ Γ hΓ => by
    rw [hBdry, Finset.mem_singleton] at hC₀; subst hC₀
    rw [hExcl, Finset.sdiff_empty] at hΓ
    rw [Finset.empty_union, hw0, one_mul]; exact hFac Γ hΓ
  rw [hBdry, Finset.sum_singleton, hw0, one_mul, hExcl, Finset.sdiff_empty] at h
  exact h

end GraphPolymers

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
