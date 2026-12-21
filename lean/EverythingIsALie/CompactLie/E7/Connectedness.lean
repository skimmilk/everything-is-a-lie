/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.Connectedness
import EverythingIsALie.CompactLie.E7.CartanConjugacy
import EverythingIsALie.CompactLie.E7.TorusCentralizer

/-!
# Unconditional Connectedness of Compact `E₇`

Proves unconditionally that `CompactE7 ⊂ USp(56)` is connected (`compactE7_isConnected`):
1. `e6ToE7_mem_connectedComp`: continuity of `e6ToE7` and connectedness of `CompactE6` place the
   entire `E₆` subgroup — and hence the first six simple reflections `e7SimpleRefl 0..5` — inside
   `e7ConnectedComp = connectedComponent (1 : CompactE7)`.
2. `e7Exp_pi_div_two_of_cube_eq_neg` (`X³ = -X ⟹ e7Exp X (π/2) = 1 + X² + X`) realizes the
   seventh reflection `e7SeventhRefl` directly as `e7Exp X₇ (π/2) ∈ e7ConnectedComp`.
3. `mem_connectedComponent_one` & `compactE7_isConnected`: Hunt's variational theorem on
   `e7ConnectedComp` + `e7_dominant_cartan_unique_of_conj` + `e7_normalizer_induces_weyl` +
   `e7_real_chamber_disjoint` + `e7_centralizer_torus_eq_range`.
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Lie
noncomputable section

/-! ### 1. Identity Connected Component `e7ConnectedComp`, `e7Exp`, and `E₆ ⊂ e7ConnectedComp` -/

/-- Identity connected component `connectedComponent (1 : CompactE7)` as a closed subgroup. -/
def e7ConnectedComp : Subgroup CompactE7 where
  carrier := connectedComponent (1 : CompactE7)
  one_mem' := mem_connectedComponent
  mul_mem' {a b} ha hb := by
    have hsub : (fun x : CompactE7 => a * x) '' connectedComponent (1 : CompactE7) ⊆ connectedComponent a := by
      have hpc : IsPreconnected ((fun x : CompactE7 => a * x) '' connectedComponent (1 : CompactE7)) :=
        isPreconnected_connectedComponent.image _ (continuous_const.mul continuous_id).continuousOn
      exact hpc.subset_connectedComponent ⟨1, mem_connectedComponent, by simp⟩
    have hca : connectedComponent a = connectedComponent (1 : CompactE7) := (connectedComponent_eq ha).symm
    exact hca ▸ hsub ⟨b, hb, rfl⟩
  inv_mem' {a} ha := by
    have hsub : (fun x : CompactE7 => x⁻¹) '' connectedComponent (1 : CompactE7) ⊆ connectedComponent (1 : CompactE7) := by
      have hpc : IsPreconnected ((fun x : CompactE7 => x⁻¹) '' connectedComponent (1 : CompactE7)) :=
        isPreconnected_connectedComponent.image _ continuous_inv.continuousOn
      exact hpc.subset_connectedComponent ⟨1, mem_connectedComponent, by simp⟩
    exact hsub ⟨a, ha, rfl⟩

lemma isCompact_e7ConnectedComp : IsCompact (e7ConnectedComp : Set CompactE7) :=
  isClosed_connectedComponent.isCompact

lemma continuous_e7Exp (X : E7LieAlg) : Continuous (e7Exp X) := by
  have hclm : Continuous (e7ExpCLM X) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_e7ExpCLM X t).continuousAt
  have hmat : Continuous (fun t : ℝ => e7ExpMat X t) :=
    continuous_pi fun i => continuous_pi fun j =>
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.apply ℝ Vec56C (Pi.single j 1))).continuous.comp hclm
  have hunit : Continuous (fun t : ℝ => (e7Exp X t).1) :=
    Continuous.subtype_mk (f := fun t => e7ExpMat X t) hmat _
  exact Continuous.subtype_mk (f := fun t => (e7Exp X t).1) hunit _

lemma e7Exp_mem_connectedComp (X : E7LieAlg) (t : ℝ) : e7Exp X t ∈ e7ConnectedComp := by
  have hpc : IsPreconnected (Set.range (e7Exp X)) := by
    rw [← Set.image_univ]; exact isPreconnected_univ.image (e7Exp X) (continuous_e7Exp X).continuousOn
  exact hpc.subset_connectedComponent ⟨0, e7Exp_zero X⟩ ⟨t, rfl⟩

lemma e7TorusAngle_mem_connectedComp (ψ : Fin 7 → ℝ) : e7TorusAngle ψ ∈ e7ConnectedComp := by
  rw [← e7Exp_ofCartan_one ψ]; exact e7Exp_mem_connectedComp (e7OfCartan ψ) 1

lemma continuous_e6ToE7 : Continuous e6ToE7 := by
  have hg : Continuous (fun g : CompactE6 => g.1.1) :=
    (continuous_subtype_val : Continuous (fun U : Matrix.unitaryGroup (Fin 27) ℂ => U.1)).comp
      (continuous_subtype_val : Continuous (fun g : CompactE6 => g.1))
  have hge (a b : Fin 27) : Continuous (fun g : CompactE6 => g.1.1 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp hg)
  have hmat : Continuous (fun g : CompactE6 => (e6ToE7 g).1.1) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hfun : (fun g : CompactE6 => (e6ToE7 g).1.1 i j) =
        fun g => (ofFreud56 ((toFreud56 (Pi.single j (1 : ℂ))).1,
          g.1.1 *ᵥ (toFreud56 (Pi.single j (1 : ℂ))).2.1,
          (e6ChargeConj g).1.1 *ᵥ (toFreud56 (Pi.single j (1 : ℂ))).2.2.1,
          (toFreud56 (Pi.single j (1 : ℂ))).2.2.2)) i := funext fun g => by
      have hv : (e6ToE7 g).1.1 i j = ((e6ToE7 g).1.1 *ᵥ Pi.single j (1 : ℂ)) i := by simp
      rw [hv]
      refine congrFun (freud56_ext ?_) i
      change toFreud56 (blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1 *ᵥ Pi.single j 1) = _
      rw [toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56]; simp
    rw [hfun]; dsimp only [ofFreud56]
    rcases freudEquiv.symm i with ⟨⟩ | a | a | ⟨⟩
    · exact continuous_const
    · change Continuous (fun g : CompactE6 => ∑ b : Fin 27, g.1.1 a b * (toFreud56 (Pi.single j (1 : ℂ))).2.1 b)
      exact continuous_finsetSum Finset.univ fun b _ => (hge a b).mul continuous_const
    · change Continuous (fun g : CompactE6 => ∑ b : Fin 27, star (g.1.1 a b) * (toFreud56 (Pi.single j (1 : ℂ))).2.2.1 b)
      exact continuous_finsetSum Finset.univ fun b _ => (continuous_star.comp (hge a b)).mul continuous_const
    · exact continuous_const
  have hunit : Continuous (fun g : CompactE6 => (e6ToE7 g).1) :=
    Continuous.subtype_mk (f := fun g => (e6ToE7 g).1.1) hmat _
  exact Continuous.subtype_mk (f := fun g => (e6ToE7 g).1) hunit _

lemma e6ToE7_mem_connectedComp (g : CompactE6) : e6ToE7 g ∈ e7ConnectedComp := by
  let _ : PreconnectedSpace CompactE6 := CompactE6TorusConj.compactE6_preconnectedSpace
  have hpc : IsPreconnected (Set.range e6ToE7) := by
    rw [← Set.image_univ]; exact isPreconnected_univ.image e6ToE7 continuous_e6ToE7.continuousOn
  exact hpc.subset_connectedComponent ⟨1, map_one e6ToE7⟩ ⟨g, rfl⟩

private lemma hasDerivAt_e7Exp_entry (X : E7LieAlg) (a b : Fin 56) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (e7Exp X r).1.1 a b) ((X.1 * (e7Exp X s).1.1) a b) s := by
  have h1 : (fun r : ℝ => (e7Exp X r).1.1 a b) = fun r => e7ExpCLM X r (Pi.single b 1) a :=
    funext fun r => by rw [← e7ExpMat_mulVec X r (Pi.single b 1)]; change _ = ((e7Exp X r).1.1 *ᵥ Pi.single b 1) a; simp
  rw [h1]
  have hd := ((ContinuousLinearMap.proj (R := ℝ) a).comp (ContinuousLinearMap.apply ℝ Vec56C (Pi.single b 1))).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_e7ExpCLM X s)
  refine hd.congr_deriv ?_
  change (X.1 *ᵥ (e7ExpCLM X s (Pi.single b 1))) a = (X.1 * (e7Exp X s).1.1) a b
  rw [← e7ExpMat_mulVec X s (Pi.single b 1)]; change (X.1 *ᵥ ((e7Exp X s).1.1 *ᵥ Pi.single b 1)) a = _
  rw [Matrix.mulVec_mulVec]; simp

private lemma e7Exp_eq_imp_eq {X Y : E7LieAlg} (h : ∀ t : ℝ, e7Exp X t = e7Exp Y t) : X = Y :=
  Subtype.ext <| Matrix.ext fun a b => by
    have hdX := hasDerivAt_e7Exp_entry X a b 0
    have hdY := hasDerivAt_e7Exp_entry Y a b 0
    rw [show (fun r : ℝ => (e7Exp X r).1.1 a b) = fun r : ℝ => (e7Exp Y r).1.1 a b from
      funext fun r => congrFun (congrFun (congrArg (fun g : CompactE7 => g.1.1) (h r)) a) b] at hdX
    simpa [e7Exp_zero, Matrix.mul_one] using hdX.unique hdY

/-- If `X : E7LieAlg` satisfies `X³ = -X`, then `e7Exp X (π / 2) = 1 + X² + X`. -/
lemma e7Exp_pi_div_two_of_cube_eq_neg (X : E7LieAlg) (hcube : X.1 * X.1 * X.1 = -X.1) :
    (e7Exp X (Real.pi / 2)).1.1 = 1 + X.1 * X.1 + X.1 := by
  let M : ℝ → Mat56C := fun s =>
    1 + ((1 - Real.cos s : ℝ) : ℂ) • (X.1 * X.1) + ((Real.sin s : ℝ) : ℂ) • X.1
  let F : ℝ → Mat56C := fun s => (e7Exp X (-s)).1.1 * M s
  have hM_deriv (c b : Fin 56) (s : ℝ) :
      HasDerivAt (fun r => M r c b) ((((Real.sin s : ℝ) : ℂ) • (X.1 * X.1) + ((Real.cos s : ℝ) : ℂ) • X.1) c b) s := by
    have hcos : HasDerivAt (fun r : ℝ => ((1 - Real.cos r : ℝ) : ℂ)) ((Real.sin s : ℝ) : ℂ) s := by
      have hd : HasDerivAt (fun r : ℝ => 1 - Real.cos r) (Real.sin s) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd
    have hsin : HasDerivAt (fun r : ℝ => ((Real.sin r : ℝ) : ℂ)) ((Real.cos s : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)
    have h1 := ((hasDerivAt_const s ((1 : Mat56C) c b)).fun_add (hcos.mul_const ((X.1 * X.1) c b))).fun_add (hsin.mul_const (X.1 c b))
    simpa [M] using h1
  have hF_const (a b : Fin 56) : F (Real.pi / 2) a b = F 0 a b := by
    have hF (s : ℝ) : HasDerivAt (fun r => F r a b) 0 s := by
      have hL (c : Fin 56) : HasDerivAt (fun r => (e7Exp X (-r)).1.1 a c) (-(X.1 * (e7Exp X (-s)).1.1) a c) s :=
        ((hasDerivAt_e7Exp_entry X a c (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
      have hR := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (hL c).fun_mul (hM_deriv c b s)
      refine hR.congr_deriv ?_
      have hcomm : (e7Exp X (-s)).1.1 * X.1 = X.1 * (e7Exp X (-s)).1.1 := Matrix.ext_of_mulVec_single fun k => by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change e7ExpMat X (-s) *ᵥ (X.1 *ᵥ Pi.single k 1) = X.1 *ᵥ (e7ExpMat X (-s) *ᵥ Pi.single k 1)
        rw [e7ExpMat_mulVec, e7ExpMat_mulVec]
        have hc : Commute ((-s) • mat56CLM X.1) (mat56CLM X.1) := ContinuousLinearMap.ext fun v => by
          change (-s) • (X.1 *ᵥ (X.1 *ᵥ v)) = X.1 *ᵥ ((-s) • (X.1 *ᵥ v))
          rw [Matrix.mulVec_smul]
        exact congrArg (fun f : Vec56C →L[ℝ] Vec56C => f (Pi.single k 1)) hc.exp_left.eq
      have hmat : -(X.1 * (e7Exp X (-s)).1.1) * M s +
          (e7Exp X (-s)).1.1 * (((Real.sin s : ℝ) : ℂ) • (X.1 * X.1) + ((Real.cos s : ℝ) : ℂ) • X.1) = 0 := by
        rw [← hcomm, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_neg, ← Matrix.mul_add]
        have hinner : -(X.1 * M s) + (((Real.sin s : ℝ) : ℂ) • (X.1 * X.1) + ((Real.cos s : ℝ) : ℂ) • X.1) = 0 := by
          dsimp only [M]
          rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hcube]
          ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
            Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [hinner, Matrix.mul_zero]
      have hsum : ∑ c : Fin 56, (-(X.1 * (e7Exp X (-s)).1.1) a c * M s c b +
          (e7Exp X (-s)).1.1 a c * ((((Real.sin s : ℝ) : ℂ) • (X.1 * X.1) + ((Real.cos s : ℝ) : ℂ) • X.1) c b)) =
          (-(X.1 * (e7Exp X (-s)).1.1) * M s +
          (e7Exp X (-s)).1.1 * (((Real.sin s : ℝ) : ℂ) • (X.1 * X.1) + ((Real.cos s : ℝ) : ℂ) • X.1)) a b := by
        simp [Matrix.mul_apply, Finset.sum_add_distrib]
      rw [hsum, hmat]; rfl
    exact is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) (Real.pi / 2) 0
  have hF_eq : (e7Exp X (-(Real.pi / 2))).1.1 * (1 + X.1 * X.1 + X.1) = 1 := Matrix.ext fun a b => by
    have h := hF_const a b
    have h0 : F 0 = 1 := by simp [F, M, e7Exp_zero]
    have hp : M (Real.pi / 2) = 1 + X.1 * X.1 + X.1 := by simp [M]
    simpa [F, h0, hp] using h
  have hinv : (e7Exp X (Real.pi / 2)).1.1 * (e7Exp X (-(Real.pi / 2))).1.1 = 1 := by
    simpa [e7Exp_zero] using congrArg (fun g : CompactE7 => g.1.1) (e7Exp_add X (Real.pi / 2) (-(Real.pi / 2))).symm
  have hm := congrArg (fun A => (e7Exp X (Real.pi / 2)).1.1 * A) hF_eq
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_one] at hm
  exact hm.symm

/-! ### 2. Seventh Simple Reflection `e7SeventhRefl` and All Seven `e7SimpleRefl i` in `e7ConnectedComp` -/

private def s7PermAux (i : Fin 56) : Fin 56 :=
  if i.1 = 0 then ⟨29, by omega⟩
  else if i.1 = 1 then ⟨30, by omega⟩
  else if i.1 = 2 then ⟨55, by omega⟩
  else if i.1 = 3 then ⟨28, by omega⟩
  else if h1 : 12 ≤ i.1 ∧ i.1 < 20 then ⟨i.1 + 27, by omega⟩
  else if i.1 = 28 then ⟨3, by omega⟩
  else if i.1 = 29 then ⟨0, by omega⟩
  else if i.1 = 30 then ⟨1, by omega⟩
  else if h2 : 39 ≤ i.1 ∧ i.1 < 47 then ⟨i.1 - 27, by omega⟩
  else if i.1 = 55 then ⟨2, by omega⟩
  else i

private def s7SignAux (i : Fin 56) : ℂ :=
  if i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 29 ∨ (39 ≤ i.1 ∧ i.1 < 47) ∨ i.1 = 55 then -1 else 1

private lemma e7SeventhReflMat_mulVec_apply (v : Vec56C) (i : Fin 56) :
    (e7SeventhReflMat *ᵥ v) i = s7SignAux i * v (s7PermAux i) := by
  have hdef : e7SeventhReflMat = Matrix.of fun r c => if s7PermAux r = c then s7SignAux r else 0 := rfl
  rw [hdef]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma e7SeventhRefl_mem_connectedComp : e7SeventhRefl ∈ e7ConnectedComp := by
  let W₀ : Vec27C := ofAlbertC (![0, 1, 0], 0, 0, 0)
  have hW₀_conj : vecConj W₀ = W₀ := albertC_ext <| by
    rw [toAlbertC_ofAlbertC]; refine Prod.ext (funext fun k => by fin_cases k <;> simp [vecConj, toAlbertC, W₀, ofAlbertC])
      (Prod.ext (funext fun i => by simp [vecConj, toAlbertC, W₀, ofAlbertC])
        (Prod.ext (funext fun i => by simp [vecConj, toAlbertC, W₀, ofAlbertC])
          (funext fun i => by simp [vecConj, toAlbertC, W₀, ofAlbertC])))
  have hdotW (Z : Vec27C) : dotProduct W₀ Z = (toAlbertC Z).1 1 := by
    rw [dotProduct_eq_albertC]; simp [W₀, toAlbertC_ofAlbertC, dotProduct, Fin.sum_univ_three]
  have hsubA (A B : Vec27C) : toAlbertC (A - B) =
      ((toAlbertC A).1 - (toAlbertC B).1, (toAlbertC A).2.1 - (toAlbertC B).2.1,
       (toAlbertC A).2.2.1 - (toAlbertC B).2.2.1, (toAlbertC A).2.2.2 - (toAlbertC B).2.2.2) := rfl
  have hnegA (A : Vec27C) : toAlbertC (-A) =
      (-(toAlbertC A).1, -(toAlbertC A).2.1, -(toAlbertC A).2.2.1, -(toAlbertC A).2.2.2) := rfl
  have hcrossW (Z : Vec27C) : albertCrossC W₀ Z = ofAlbertC (![(toAlbertC Z).1 2, 0, (toAlbertC Z).1 0], 0, -(toAlbertC Z).2.2.1, 0) := by
    rw [albertCrossC]; apply albertC_ext
    have hm0L (y : OctC) : octMulC 0 y = 0 := by simpa using octMulC_smul_left 0 0 y
    have hm0R (x : OctC) : octMulC x 0 = 0 := by simpa using octMulC_smul_right 0 x 0
    have hc0 : octConjC 0 = 0 := by simpa using octConjC_smul 0 0
    simp only [hsubA, albertSharpC_eq_blocks, toAlbertC_add, toAlbertC_ofAlbertC, W₀,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_add, hm0L, hc0]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring)
      (Prod.ext (funext fun i => by simp) (Prod.ext (funext fun i => by simp; ring) (funext fun i => by simp)))
  let X₇ : E7LieAlg := ⟨e7OffMat W₀, e7OffMat_mem W₀⟩
  have hX₇_act (v : Vec56C) : toFreud56 (X₇.1 *ᵥ v) =
      ((toAlbertC (toFreud56 v).2.2.1).1 1,
       ofAlbertC (![-(toAlbertC (toFreud56 v).2.2.1).1 2, (toFreud56 v).2.2.2, -(toAlbertC (toFreud56 v).2.2.1).1 0], 0, (toAlbertC (toFreud56 v).2.2.1).2.2.1, 0),
       ofAlbertC (![(toAlbertC (toFreud56 v).2.1).1 2, -(toFreud56 v).1, (toAlbertC (toFreud56 v).2.1).1 0], 0, -(toAlbertC (toFreud56 v).2.1).2.2.1, 0),
       -(toAlbertC (toFreud56 v).2.1).1 1) := by
    change toFreud56 (e7OffMat W₀ *ᵥ v) = _
    rw [e7OffMat_mulVec, hW₀_conj, toFreud56_sub, e7EMinusAct, e7EPlusAct, toFreud56_ofFreud56, toFreud56_ofFreud56,
      hdotW, hdotW, hcrossW, hcrossW]
    refine Prod.ext (by ring) (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) (by ring))) <;>
      (rw [hsubA, toAlbertC_smul, toAlbertC_ofAlbertC, toAlbertC_ofAlbertC]
       refine Prod.ext (funext fun k => by fin_cases k <;> simp [toAlbertC_ofAlbertC])
         (Prod.ext (funext fun i => by simp [toAlbertC_ofAlbertC])
           (Prod.ext (funext fun i => by simp [toAlbertC_ofAlbertC]) (funext fun i => by simp [toAlbertC_ofAlbertC]))))
  have hX₇_sq (v : Vec56C) : toFreud56 ((X₇.1 * X₇.1) *ᵥ v) =
      (-(toFreud56 v).1,
       ofAlbertC (![-(toAlbertC (toFreud56 v).2.1).1 0, -(toAlbertC (toFreud56 v).2.1).1 1, -(toAlbertC (toFreud56 v).2.1).1 2], 0, -(toAlbertC (toFreud56 v).2.1).2.2.1, 0),
       ofAlbertC (![-(toAlbertC (toFreud56 v).2.2.1).1 0, -(toAlbertC (toFreud56 v).2.2.1).1 1, -(toAlbertC (toFreud56 v).2.2.1).1 2], 0, -(toAlbertC (toFreud56 v).2.2.1).2.2.1, 0),
       -(toFreud56 v).2.2.2) := by
    rw [← Matrix.mulVec_mulVec, hX₇_act, hX₇_act]
    refine Prod.ext (by simp [toAlbertC_ofAlbertC]) (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) (by simp [toAlbertC_ofAlbertC]))) <;>
      (rw [toAlbertC_ofAlbertC]; refine Prod.ext (funext fun k => by fin_cases k <;> simp [toAlbertC_ofAlbertC])
        (Prod.ext (funext fun i => by simp [toAlbertC_ofAlbertC])
          (Prod.ext (funext fun i => by simp [toAlbertC_ofAlbertC]) (funext fun i => by simp [toAlbertC_ofAlbertC]))))
  have hcube : X₇.1 * X₇.1 * X₇.1 = -X₇.1 := Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hX₇_act, hX₇_sq, Matrix.neg_mulVec, toFreud56_neg, hX₇_act]
    refine Prod.ext (by simp [toAlbertC_ofAlbertC]) (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) (by simp [toAlbertC_ofAlbertC]))) <;>
      (rw [toAlbertC_ofAlbertC, hnegA, toAlbertC_ofAlbertC]; refine Prod.ext (funext fun k => by fin_cases k <;> simp [toAlbertC_ofAlbertC])
        (Prod.ext (funext fun i => by simp [toAlbertC_ofAlbertC])
          (Prod.ext (funext fun i => by simp [toAlbertC_ofAlbertC]) (funext fun i => by simp [toAlbertC_ofAlbertC]))))
  have hs7 (v : Vec56C) : toFreud56 (e7SeventhReflMat *ᵥ v) =
      ((toAlbertC (toFreud56 v).2.2.1).1 1,
       ofAlbertC (![-(toAlbertC (toFreud56 v).2.2.1).1 2, (toFreud56 v).2.2.2, -(toAlbertC (toFreud56 v).2.2.1).1 0],
         (toAlbertC (toFreud56 v).2.1).2.1, (toAlbertC (toFreud56 v).2.2.1).2.2.1, (toAlbertC (toFreud56 v).2.1).2.2.2),
       ofAlbertC (![(toAlbertC (toFreud56 v).2.1).1 2, -(toFreud56 v).1, (toAlbertC (toFreud56 v).2.1).1 0],
         (toAlbertC (toFreud56 v).2.2.1).2.1, -(toAlbertC (toFreud56 v).2.1).2.2.1, (toAlbertC (toFreud56 v).2.2.1).2.2.2),
       -(toAlbertC (toFreud56 v).2.1).1 1) := by
    have hrow := e7SeventhReflMat_mulVec_apply v
    refine Prod.ext ?_ (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) ?_))
    · change (e7SeventhReflMat *ᵥ v) 0 = v 29; rw [hrow]; simp [s7SignAux, s7PermAux]
    · rw [toAlbertC_ofAlbertC]
      refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
      · fin_cases k
        · change (e7SeventhReflMat *ᵥ v) 1 = -v 30; rw [hrow]; simp [s7SignAux, s7PermAux]
        · change (e7SeventhReflMat *ᵥ v) 2 = v 55; rw [hrow]; simp [s7SignAux, s7PermAux]
        · change (e7SeventhReflMat *ᵥ v) 3 = -v 28; rw [hrow]; simp [s7SignAux, s7PermAux]
      · change (e7SeventhReflMat *ᵥ v) ⟨1 + (3 + j.1), _⟩ = v ⟨1 + (3 + j.1), _⟩
        rw [hrow]; fin_cases j <;> simp [s7SignAux, s7PermAux]
      · change (e7SeventhReflMat *ᵥ v) ⟨1 + (11 + j.1), _⟩ = v ⟨28 + (11 + j.1), _⟩
        rw [hrow]; fin_cases j <;> simp [s7SignAux, s7PermAux]
      · change (e7SeventhReflMat *ᵥ v) ⟨1 + (19 + j.1), _⟩ = v ⟨1 + (19 + j.1), _⟩
        rw [hrow]; fin_cases j <;> simp [s7SignAux, s7PermAux]
    · rw [toAlbertC_ofAlbertC]
      refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
      · fin_cases k
        · change (e7SeventhReflMat *ᵥ v) 28 = v 3; rw [hrow]; simp [s7SignAux, s7PermAux]
        · change (e7SeventhReflMat *ᵥ v) 29 = -v 0; rw [hrow]; simp [s7SignAux, s7PermAux]
        · change (e7SeventhReflMat *ᵥ v) 30 = v 1; rw [hrow]; simp [s7SignAux, s7PermAux]
      · change (e7SeventhReflMat *ᵥ v) ⟨28 + (3 + j.1), _⟩ = v ⟨28 + (3 + j.1), _⟩
        rw [hrow]; fin_cases j <;> simp [s7SignAux, s7PermAux]
      · change (e7SeventhReflMat *ᵥ v) ⟨28 + (11 + j.1), _⟩ = -v ⟨1 + (11 + j.1), _⟩
        rw [hrow]; fin_cases j <;> simp [s7SignAux, s7PermAux]
      · change (e7SeventhReflMat *ᵥ v) ⟨28 + (19 + j.1), _⟩ = v ⟨28 + (19 + j.1), _⟩
        rw [hrow]; fin_cases j <;> simp [s7SignAux, s7PermAux]
    · change (e7SeventhReflMat *ᵥ v) 55 = -v 2; rw [hrow]; simp [s7SignAux, s7PermAux]
  have h1eq : 1 + X₇.1 * X₇.1 + X₇.1 = e7SeventhRefl.1.1 := Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, toFreud56_add, toFreud56_add, hX₇_sq, hX₇_act]
    change _ = toFreud56 (e7SeventhReflMat *ᵥ Pi.single j 1); rw [hs7]
    refine Prod.ext (by ring) (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) (by ring))) <;>
      (rw [toAlbertC_add, toAlbertC_add, toAlbertC_ofAlbertC, toAlbertC_ofAlbertC, toAlbertC_ofAlbertC]
       refine Prod.ext (funext fun k => by fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
           Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring))
         (Prod.ext (funext fun i => by simp) (Prod.ext (funext fun i => by simp) (funext fun i => by simp))))
  have hexp : e7Exp X₇ (Real.pi / 2) = e7SeventhRefl := Subtype.ext <| Subtype.ext <| (e7Exp_pi_div_two_of_cube_eq_neg X₇ hcube).trans h1eq
  rw [← hexp]; exact e7Exp_mem_connectedComp X₇ (Real.pi / 2)

/-- **All seven simple reflections `e7SimpleRefl (i : Fin 7)` lie in `e7ConnectedComp`.** -/
theorem e7SimpleRefl_mem_connectedComp (i : Fin 7) : e7SimpleRefl i ∈ e7ConnectedComp := by
  fin_cases i
  · exact e6ToE7_mem_connectedComp (e6SimpleRefl 0)
  · exact e6ToE7_mem_connectedComp (e6SimpleRefl 1)
  · exact e6ToE7_mem_connectedComp (e6SimpleRefl 2)
  · exact e6ToE7_mem_connectedComp (e6SimpleRefl 3)
  · exact e6ToE7_mem_connectedComp (e6SimpleRefl 4)
  · exact e6ToE7_mem_connectedComp (e6SimpleRefl 5)
  · exact e7SeventhRefl_mem_connectedComp

/-! ### 3. Unconditional Connectedness of `CompactE7` -/

private lemma e7Bracket_e7AdAct (h : CompactE7) (X Y : E7LieAlg) :
    e7Bracket (e7AdAct h X) (e7AdAct h Y) = e7AdAct h (e7Bracket X Y) :=
  Subtype.ext <| by
    change (h.1.1 * X.1 * h.1.1ᴴ) * (h.1.1 * Y.1 * h.1.1ᴴ) - (h.1.1 * Y.1 * h.1.1ᴴ) * (h.1.1 * X.1 * h.1.1ᴴ) =
      h.1.1 * (X.1 * Y.1 - Y.1 * X.1) * h.1.1ᴴ
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1 <;> (simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc h.1.1ᴴ h.1.1, unit56_h_mul h.1, Matrix.one_mul])

/-- **Unconditional Connectedness of Compact `E₇`:** every element `g : CompactE7` lies in
`connectedComponent (1 : CompactE7)`. -/
theorem mem_connectedComponent_one (g : CompactE7) : g ∈ e7ConnectedComp := by
  let K : Subgroup (Matrix.orthogonalGroup (Fin 133) ℝ) := e7ConnectedComp.map e7AdO133
  have hK_compact : IsCompact (K : Set (Matrix.orthogonalGroup (Fin 133) ℝ)) := by
    have himg : (K : Set (Matrix.orthogonalGroup (Fin 133) ℝ)) = e7AdO133 '' (e7ConnectedComp : Set CompactE7) := by ext x; simp [K]
    rw [himg]; exact isCompact_e7ConnectedComp.image continuous_e7AdO133
  obtain ⟨u, huK, hmax, hcomm⟩ := hunt_variational_commuting
    e7CoordBracket e7CoordBracket_add_right e7CoordBracket_smul_right e7CoordBracket_skew
    dotProduct_e7CoordBracket_skew K hK_compact
    (fun z t => ⟨e7AdO133 (e7Exp (e7Coord.symm z) t), Subgroup.mem_map_of_mem _ (e7Exp_mem_connectedComp _ t), fun v => by
      simpa [LinearEquiv.apply_symm_apply] using e7AdO133_e7Exp_eq_exp_ad (e7Coord.symm z) t v⟩)
    (e7Coord (e7AdAct g e7RegCartan)) (e7Coord e7RegCartan)
  obtain ⟨k, hkK, rfl⟩ := huK
  let h : CompactE7 := k * g
  have hAd_h : e7AdAct h e7RegCartan = e7AdAct k (e7AdAct g e7RegCartan) := e7AdAct_mul k g e7RegCartan
  have hbr : e7Bracket (e7AdAct h e7RegCartan) e7RegCartan = 0 := e7Coord.injective <| by
    rw [map_zero, hAd_h]; simpa [e7CoordBracket, e7AdO133_mulVec, LinearEquiv.symm_apply_apply] using hcomm
  obtain ⟨ψ, hψ⟩ := (e7_bracket_reg_eq_zero_iff (e7AdAct h e7RegCartan)).mp hbr
  have hdom : IsDominantE7Cartan ψ := fun j => by
    have hgj : e7SimpleRefl j ∈ e7ConnectedComp := e7SimpleRefl_mem_connectedComp j
    have hgj_act : e7AdAct (e7SimpleRefl j) (e7OfCartan ψ) = e7OfCartan (e7WeylAngleAct (e7Refl j) ψ) := by
      have hexp (t : ℝ) : e7Exp (e7AdAct (e7SimpleRefl j) (e7OfCartan ψ)) t = e7Exp (e7OfCartan (e7WeylAngleAct (e7Refl j) ψ)) t := by
        rw [← e7Exp_conj, e7Exp_ofCartan_eq_torus, e7Exp_ofCartan_eq_torus, e7SimpleRefl_conj]
        congr 1; simp only [e7WeylAngleAct, Matrix.mulVec_smul]
      exact e7Exp_eq_imp_eq hexp
    have hle := hmax (e7AdO133 (e7SimpleRefl j * k)) (Subgroup.mem_map_of_mem _ (mul_mem hgj hkK))
    rw [map_mul, show (e7AdO133 (e7SimpleRefl j) * e7AdO133 k).1 = (e7AdO133 (e7SimpleRefl j)).1 * (e7AdO133 k).1 from rfl,
      ← Matrix.mulVec_mulVec, e7AdO133_mulVec, e7AdO133_mulVec, ← hAd_h, hψ, hgj_act,
      dotProduct_e7Coord, dotProduct_e7Coord, e7RegCartan, e7Inner_ofCartan, e7Inner_ofCartan] at hle
    have hsr : e7SimpleRootPair (e7WeylAngleAct (e7Refl j) ψ) =
        e7SimpleRootPair ψ - e7SimpleRootPair ψ j • (fun i => (CompactE7.e7SimpleRoot j i : ℝ)) := by
      rw [e7SimpleRootPair_weylAngleAct]; funext i
      simp only [e7WeylMatR, CompactE7.e7Refl, CompactE7.e7ReflMat, CompactE7.e7SimpleRoot,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_sub, Int.cast_ite,
        Int.cast_one, Int.cast_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdot_eq (φ : Fin 7 → ℝ) : φ ⬝ᵥ (e7CartanR *ᵥ e7RhoAngle) = (1 / 2 : ℝ) * ((fun _ => (1 : ℝ)) ⬝ᵥ (e7GramR *ᵥ e7SimpleRootPair φ)) := by
      rw [e7CartanR_mulVec_rho, e7SimpleRootPair, Matrix.mulVec_mulVec, e7GramR_mul_e7CartanR, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring
    have hgsr : e7GramR *ᵥ (fun i => (CompactE7.e7SimpleRoot j i : ℝ)) = (2 : ℝ) • Pi.single j 1 := by
      funext i; have h1 := congrFun (congrFun CompactE7.e7Gram_mul_e7Cartan i) j
      have hsym (m : Fin 7) : CompactE7.e7Cartan j m = CompactE7.e7Cartan m j := by fin_cases j <;> fin_cases m <;> decide
      simp only [e7GramR, CompactE7.e7SimpleRoot, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] at h1 ⊢
      have hcast : ∑ m : Fin 7, (CompactE7.e7Gram i m : ℝ) * (CompactE7.e7Cartan j m : ℝ) =
          (((∑ m : Fin 7, CompactE7.e7Gram i m * CompactE7.e7Cartan m j : ℤ) : ℝ)) := by simp only [Int.cast_sum, Int.cast_mul, hsym]
      rw [hcast, h1]; by_cases hij : i = j <;> simp [hij]
    rw [hdot_eq, hdot_eq, hsr, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hgsr, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hle
    linarith
  have hinv_act : e7AdAct h⁻¹ (e7OfCartan ψ) = e7OfCartan e7RhoAngle := by
    rw [← hψ, ← e7AdAct_mul, inv_mul_cancel, e7AdAct_one, e7RegCartan]
  have hψ_rho : ψ = e7RhoAngle := e7_dominant_cartan_unique_of_conj hdom
    (fun j => by rw [e7SimpleRootPair, e7CartanR_mulVec_rho]; norm_num) h⁻¹ hinv_act
  rw [hψ_rho] at hψ
  have hnorm : ∀ φ : Fin 7 → ℝ, ∃ φ' : Fin 7 → ℝ, e7AdAct h (e7OfCartan φ) = e7OfCartan φ' := fun φ => by
    refine (e7_bracket_reg_eq_zero_iff (e7AdAct h (e7OfCartan φ))).mp ?_
    have hcomm_c : e7Bracket (e7OfCartan φ) e7RegCartan = 0 := (e7_bracket_reg_eq_zero_iff (e7OfCartan φ)).mpr ⟨φ, rfl⟩
    change e7Bracket (e7AdAct h (e7OfCartan φ)) (e7OfCartan e7RhoAngle) = 0
    rw [← hψ, e7Bracket_e7AdAct, hcomm_c]; exact Subtype.ext <| by change h.1.1 * 0 * h.1.1ᴴ = 0; simp
  obtain ⟨w, hw⟩ := e7_normalizer_induces_weyl h hnorm
  have hw_rho : e7WeylAngleAct w e7RhoAngle = e7RhoAngle := e7OfCartan_injective ((hw e7RhoAngle).symm.trans hψ)
  have hw1 : w = 1 := (e7_real_chamber_disjoint (e7SimpleRootPair e7RhoAngle) (e7SimpleRootPair e7RhoAngle)
    (fun j => by rw [e7SimpleRootPair, e7CartanR_mulVec_rho]; norm_num)
    (fun j => by rw [e7SimpleRootPair, e7CartanR_mulVec_rho]; norm_num) w
    (by rw [← e7SimpleRootPair_weylAngleAct, hw_rho])).2
  have hh_comm : ∀ φ : Fin 7 → ℝ, h * e7TorusAngle φ = e7TorusAngle φ * h := fun φ => by
    have hconj := e7Exp_conj h (e7OfCartan φ) 1
    rw [hw φ, hw1, e7WeylAngleAct_one, e7Exp_ofCartan_one] at hconj
    exact mul_inv_eq_iff_eq_mul.mp hconj
  obtain ⟨φ₀, hφ₀⟩ := e7_centralizer_torus_eq_range h hh_comm
  have hhK : h ∈ e7ConnectedComp := hφ₀ ▸ e7TorusAngle_mem_connectedComp φ₀
  have hg_eq : g = k⁻¹ * h := by simp [h]
  rw [hg_eq]; exact mul_mem (inv_mem hkK) hhK

/-- **Compact `E₇` is Connected:** `ConnectedSpace CompactE7`. -/
theorem compactE7_isConnected : ConnectedSpace CompactE7 :=
  { toPreconnectedSpace := ⟨by
      have h : (Set.univ : Set CompactE7) = connectedComponent (1 : CompactE7) :=
        (Set.eq_univ_of_forall mem_connectedComponent_one).symm
      rw [h]; exact isPreconnected_connectedComponent⟩
    toNonempty := ⟨1⟩ }

end
end EverythingIsALie.CompactLie.E7Haar
