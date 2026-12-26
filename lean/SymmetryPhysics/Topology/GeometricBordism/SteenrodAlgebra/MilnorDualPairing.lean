/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.MilnorDualPairingCore
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.MilnorDualGrading
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Milnor Dual Hopf Pairing: Degree Compatibility and Perfectness

Completes the Milnor Hopf duality theorem on top of `MilnorDualPairingCore` and
`MilnorDualGrading`:

1. **Degree Compatibility (`milnorPairing_deg_ne`):** `⟨a, x⟩ = 0` whenever `a ∈ 𝒜_{d₁}`,
   `x ∈ (𝒜_*)_{d₂}`, and `d₁ ≠ d₂`.
2. **Faithfulness Injectivity (`coeff_sqPolyAction_prodX_pow2`, `milnorPairingMap_injective`):**
   the action of `a ∈ 𝒜` on `x₀ ⋯ x_{m-1}` extracts `⟨a, ∏ ξ_{rᵢ}⟩`, so `sqPolyAction_faithful`
   implies injectivity of `milnorPairingMap d : 𝒜_d →ₗ Dual((𝒜_*)_d)`.
3. **Perfectness (`milnorDual_hopf_pairing`):** combining injectivity with `finrank_milnorDeg`
   yields bijectivity of `milnorPairingMap d` in every degree `d`, together with low-degree checks.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct

/-! ### Part 1: Degree Compatibility -/

private lemma steenrodCoprod_mem_graded {d : ℕ} {a : SteenrodAlgebra} (ha : a ∈ steenrodDeg d) :
    steenrodCoprod a ∈ Submodule.span (ZMod 2)
      { z | ∃ d1 d2 u v, d1 + d2 = d ∧ u ∈ steenrodDeg d1 ∧ v ∈ steenrodDeg d2 ∧ z = u ⊗ₜ[ZMod 2] v } := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨I, rfl, rfl⟩
    induction I with
    | nil =>
      rw [sqMonomial_nil, map_one, Algebra.TensorProduct.one_def]
      exact Submodule.subset_span ⟨0, 0, 1, 1, rfl, one_mem_steenrodDeg, one_mem_steenrodDeg, rfl⟩
    | cons k L ih =>
      rw [sqMonomial_cons, map_mul, steenrodCoprod_sqGen, Finset.sum_mul, List.sum_cons]
      refine Submodule.sum_mem _ fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      generalize steenrodCoprod (sqMonomial L) = w at ih ⊢
      induction ih using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨d1, d2, u, v, hsum, hu, hv, rfl⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.subset_span ⟨p.1 + d1, p.2 + d2, sqGen p.1 * u, sqGen p.2 * v, by omega,
          mul_mem_steenrodDeg (sqGen_mem_steenrodDeg p.1) hu,
          mul_mem_steenrodDeg (sqGen_mem_steenrodDeg p.2) hv, rfl⟩
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact add_mem ih1 ih2
      | smul r _ _ ihs => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihs
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

/-- Degree compatibility of the Milnor pairing: `⟨a, x⟩ = 0` when `deg a ≠ deg x`. -/
theorem milnorPairing_deg_ne {d1 d2 : ℕ} (hne : d1 ≠ d2)
    {a : SteenrodAlgebra} (ha : a ∈ steenrodDeg d1)
    {x : MilnorDualSteenrod} (hx : x ∈ milnorDeg d2) :
    milnorPairing a x = 0 := by
  have hsingle : ∀ k n, milnorMonoDeg (Finsupp.single k n) = n * xiDeg (k + 1) :=
    fun k n => Finsupp.sum_single_index (zero_mul _)
  have hmono : ∀ (e : ℕ →₀ ℕ) (d : ℕ) (u : SteenrodAlgebra),
      u ∈ steenrodDeg d → d ≠ milnorMonoDeg e → milnorPairing u (MvPolynomial.monomial e 1) = 0 := by
    intro e; induction e using Finsupp.induction with
    | zero =>
      intro d u hu hne0
      rw [MvPolynomial.monomial_zero', map_one, milnorPairing_one]
      rw [milnorMonoDeg_zero] at hne0
      exact steenrodCounit_of_mem_steenrodDeg_pos (Nat.pos_of_ne_zero hne0) hu
    | single_add k c e hk hc ih =>
      clear hk hc; induction c with
      | zero => simpa using ih
      | succ c' ihc =>
        intro d u hu hne'
        have hmul : MvPolynomial.monomial (Finsupp.single k (c' + 1) + e) (1 : ZMod 2) =
            xiGen (k + 1) * MvPolynomial.monomial (Finsupp.single k c' + e) 1 := by
          rw [xiGen_succ, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← add_assoc,
            ← Finsupp.single_add, add_comm 1 c']
        rw [hmul, milnorPairing_mul_right]
        have hdeg : milnorMonoDeg (Finsupp.single k (c' + 1) + e) =
            xiDeg (k + 1) + milnorMonoDeg (Finsupp.single k c' + e) := by
          rw [milnorMonoDeg_add, milnorMonoDeg_add, hsingle, hsingle]; ring
        have hcop := steenrodCoprod_mem_graded hu
        generalize steenrodCoprod u = w at hcop ⊢
        induction hcop using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨da, db, ua, ub, hsum, hua, hub, rfl⟩
          rw [milnorPairingTensor_tmul]
          by_cases hda : da = xiDeg (k + 1)
          · rw [ihc db ub hub (by omega), mul_zero]
          · have h0 : milnorPairing ua (xiGen (k + 1)) = 0 := by
              rw [milnorPairing_xiGen]; by_contra hnz
              have hw := sqPolyAction_isHomogeneous hua (MvPolynomial.isHomogeneous_X (ZMod 2) (0 : Fin 1)) hnz
              simp [Finsupp.weight_apply] at hw
              have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; simp only [xiDeg] at hda; omega
            rw [h0, zero_mul]
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, ih1, ih2, add_zero]
        | smul _ _ _ ihs => rw [map_smul, LinearMap.smul_apply, ihs, smul_zero]
  rw [MvPolynomial.as_sum x, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [show MvPolynomial.monomial e (MvPolynomial.coeff e x) =
      MvPolynomial.coeff e x • MvPolynomial.monomial e 1 by simp [MvPolynomial.smul_monomial],
    map_smul, hmono e d1 a ha (by rw [hx e he]; exact hne), smul_zero]

/-! ### Part 2: Faithfulness Injectivity and Perfectness -/

/-- Degree-`d` pairing linear map `𝒜_d →ₗ[ZMod 2] Dual((𝒜_*)_d)`. -/
noncomputable def milnorPairingMap (d : ℕ) :
    steenrodDeg d →ₗ[ZMod 2] Module.Dual (ZMod 2) (milnorDeg d) where
  toFun a :=
    { toFun := fun x => milnorPairing a.1 x.1
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun _ _ => map_smul _ _ _ }
  map_add' _ _ := by apply LinearMap.ext; intro _; simp [map_add]
  map_smul' _ _ := by apply LinearMap.ext; intro _; simp [map_smul]

private lemma sqPolyAction_rename {m1 m2 : ℕ} (σ : Fin m1 → Fin m2) (a : SteenrodAlgebra)
    (f : PolyMod2 m1) :
    sqPolyAction m2 a (MvPolynomial.rename σ f) = MvPolynomial.rename σ (sqPolyAction m1 a f) := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) SteenrodRel a
  induction w using FreeAlgebra.induction generalizing f with
  | grade0 r =>
    change sqPolyAction m2 (steenrodMk (algebraMap (ZMod 2) FreeSteenrod r)) _ =
      MvPolynomial.rename σ (sqPolyAction m1 (steenrodMk (algebraMap (ZMod 2) FreeSteenrod r)) f)
    simp [Algebra.algebraMap_eq_smul_one, map_smul]
  | grade1 n =>
    change sqPolyAction m2 (sqGen n) (MvPolynomial.rename σ f) =
      MvPolynomial.rename σ (sqPolyAction m1 (sqGen n) f)
    rw [sqPolyAction_sqGen, sqPolyAction_sqGen]
    have hcomp : (totalSqPoly m2).comp (MvPolynomial.rename σ) =
        (Polynomial.mapAlgHom (MvPolynomial.rename σ)).comp (totalSqPoly m1) := by
      apply MvPolynomial.algHom_ext; intro i; simp [totalSqPoly]
    simpa [sqPolyOp_apply, Polynomial.coeff_map] using
      congrArg (fun P => P.coeff n) (AlgHom.congr_fun hcomp f)
  | add _ _ ih1 ih2 => simp [map_add, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [map_mul, Module.End.mul_apply, ih1, ih2]

private lemma coeff_rename_castSucc_last {m : ℕ} (f : PolyMod2 m) (g : PolyMod2 1)
    (e1 : Fin m →₀ ℕ) (k : ℕ) :
    MvPolynomial.coeff (e1.mapDomain Fin.castSucc + Finsupp.single (Fin.last m) k)
      (MvPolynomial.rename Fin.castSucc f * MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) g) =
    MvPolynomial.coeff e1 f * MvPolynomial.coeff (Finsupp.single 0 k) g := by
  let snoc : (Fin m →₀ ℕ) → (Fin 1 →₀ ℕ) → (Fin (m + 1) →₀ ℕ) :=
    fun a b => a.mapDomain Fin.castSucc + b.mapDomain (fun _ : Fin 1 => Fin.last m)
  have hnot1 : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := by
    rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
  have hnot2 : ∀ i : Fin m, i.castSucc ∉ Set.range (fun _ : Fin 1 => Fin.last m) := by
    intro i; rintro ⟨_, hj⟩; exact Fin.castSucc_ne_last i hj.symm
  have hsnoc_inj : ∀ a b c d, snoc a b = snoc c d ↔ a = c ∧ b = d := fun a b c d => by
    constructor
    · intro h; refine ⟨Finsupp.ext fun i => ?_, Finsupp.ext fun i => ?_⟩
      · have hi := congrArg (fun u : Fin (m + 1) →₀ ℕ => u i.castSucc) h
        simp only [snoc, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective m),
          Finsupp.mapDomain_of_notMem_range _ _ (hnot2 i), add_zero] at hi; exact hi
      · fin_cases i
        have hi := congrArg (fun u : Fin (m + 1) →₀ ℕ => u (Fin.last m)) h
        have hb : b = Finsupp.single 0 (b 0) := Finsupp.ext fun r => by fin_cases r; simp
        have hd : d = Finsupp.single 0 (d 0) := Finsupp.ext fun r => by fin_cases r; simp
        simp only [snoc, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot1, zero_add] at hi
        rw [hb, hd, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hi
        simpa using hi
    · rintro ⟨rfl, rfl⟩; rfl
  have htarget : e1.mapDomain Fin.castSucc + Finsupp.single (Fin.last m) k =
      snoc e1 (Finsupp.single 0 k) := by simp [snoc, Finsupp.mapDomain_single]
  have hmul : MvPolynomial.rename Fin.castSucc f * MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) g =
      ∑ a ∈ f.support, ∑ b ∈ g.support,
        MvPolynomial.monomial (snoc a b) (MvPolynomial.coeff a f * MvPolynomial.coeff b g) := by
    conv_lhs => rw [MvPolynomial.as_sum f, MvPolynomial.as_sum g]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, snoc]
  rw [htarget, hmul, MvPolynomial.coeff_sum]
  have hinner : ∀ a ∈ f.support, MvPolynomial.coeff (snoc e1 (Finsupp.single 0 k))
      (∑ b ∈ g.support, MvPolynomial.monomial (snoc a b) (MvPolynomial.coeff a f * MvPolynomial.coeff b g)) =
      if a = e1 then MvPolynomial.coeff e1 f * MvPolynomial.coeff (Finsupp.single 0 k) g else 0 := by
    intro a _; rw [MvPolynomial.coeff_sum]
    by_cases ha : a = e1
    · subst ha; rw [if_pos rfl]
      by_cases hb : Finsupp.single (0 : Fin 1) k ∈ g.support
      · rw [Finset.sum_eq_single (Finsupp.single 0 k)]
        · simp [MvPolynomial.coeff_monomial]
        · intro b _ hne; rw [MvPolynomial.coeff_monomial, if_neg (by rw [hsnoc_inj]; simp [hne])]
        · intro hnot; exact absurd hb hnot
      · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
        refine Finset.sum_eq_zero fun b hb' => ?_
        have hne : b ≠ Finsupp.single (0 : Fin 1) k := fun h => hb (h ▸ hb')
        rw [MvPolynomial.coeff_monomial, if_neg (by rw [hsnoc_inj]; simp [hne])]
    · rw [if_neg ha]
      exact Finset.sum_eq_zero fun b _ => by rw [MvPolynomial.coeff_monomial, if_neg (by rw [hsnoc_inj]; simp [ha])]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]

/-- Evaluation of `a ∈ 𝒜` on `x₀ ⋯ x_{m-1}` extracts Milnor monomial pairings. -/
theorem coeff_sqPolyAction_prodX_pow2 :
    ∀ (m : ℕ) (a : SteenrodAlgebra) (r : Fin m → ℕ),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun i => 2 ^ r i)
        (sqPolyAction m a (prodX m)) =
      milnorPairing a (∏ i : Fin m, xiGen (r i))
  | 0, a, r => by
    have h0 : sqPolyAction 0 a 1 = steenrodCounit a • (1 : PolyMod2 0) := by
      have ha : a ∈ ⨆ d : ℕ, steenrodDeg d := by rw [iSup_steenrodDeg_eq_top]; trivial
      induction ha using Submodule.iSup_induction' with
      | mem d u hu =>
        cases d with
        | zero =>
          have hu0 : u = steenrodCounit u • (1 : SteenrodAlgebra) := by
            have h1 := degProj_of_mem_steenrodDeg (d := 0) hu
            rw [if_pos rfl, degProj_zero_eq_counit] at h1; exact h1.symm
          rw [hu0]; simp [map_smul]
        | succ d' =>
          rw [steenrodCounit_of_mem_steenrodDeg_pos (Nat.succ_pos d') hu, zero_smul]
          ext e; have he0 : e = 0 := by ext i; exact i.elim0
          by_contra hnz
          have hw := sqPolyAction_isHomogeneous hu (MvPolynomial.isHomogeneous_one (Fin 0) (ZMod 2)) hnz
          rw [he0] at hw; simp at hw
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, map_add, add_smul, ih1, ih2]
    have hprod : prodX 0 = 1 := rfl
    have he0 : (Finsupp.equivFunOnFinite.symm fun i : Fin 0 => 2 ^ r i) = 0 :=
      Finsupp.ext fun i => i.elim0
    rw [hprod, h0, Fintype.prod_empty, milnorPairing_one, MvPolynomial.coeff_smul, he0,
      MvPolynomial.coeff_one, if_pos rfl, smul_eq_mul, mul_one]
  | m + 1, a, r => by
    have hprod : prodX (m + 1) =
        MvPolynomial.rename Fin.castSucc (prodX m) *
          MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) (MvPolynomial.X 0) := by
      simp [prodX, Fin.prod_univ_castSucc, map_prod]
    have hnot1 : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := by
      rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
    have hexp : (Finsupp.equivFunOnFinite.symm fun i : Fin (m + 1) => 2 ^ r i) =
        (Finsupp.equivFunOnFinite.symm fun i : Fin m => 2 ^ r i.castSucc).mapDomain Fin.castSucc +
          Finsupp.single (Fin.last m) (2 ^ r (Fin.last m)) := by
      apply Finsupp.ext; intro i; refine Fin.lastCases ?_ ?_ i
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.mapDomain_of_notMem_range _ _ hnot1, zero_add]; rfl
      · intro j
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j),
          add_zero, Finsupp.mapDomain_apply (Fin.castSucc_injective m)]; rfl
    rw [hprod, sqPolyAction_mul_poly, Fin.prod_univ_castSucc, milnorPairing_mul_right, hexp]
    have hlin : ∀ z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
        MvPolynomial.coeff
          ((Finsupp.equivFunOnFinite.symm fun i : Fin m => 2 ^ r i.castSucc).mapDomain Fin.castSucc +
            Finsupp.single (Fin.last m) (2 ^ r (Fin.last m)))
          (mulEvalPoly (m + 1) (MvPolynomial.rename Fin.castSucc (prodX m))
            (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) (MvPolynomial.X 0)) z) =
        milnorPairingTensor z ((∏ i : Fin m, xiGen (r i.castSucc)) ⊗ₜ[ZMod 2] xiGen (r (Fin.last m))) :=
      fun z => by induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          change MvPolynomial.coeff _
            (sqPolyAction (m + 1) u (MvPolynomial.rename Fin.castSucc (prodX m)) *
              sqPolyAction (m + 1) v (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) (MvPolynomial.X 0))) = _
          rw [sqPolyAction_rename, sqPolyAction_rename, coeff_rename_castSucc_last,
            coeff_sqPolyAction_prodX_pow2 m u (fun i => r i.castSucc), milnorPairingTensor_tmul,
            milnorPairing_xiGen]
        | add _ _ ih1 ih2 => rw [map_add, MvPolynomial.coeff_add, map_add, LinearMap.add_apply, ih1, ih2]
    exact hlin (steenrodCoprod a)

/-- Injectivity of `milnorPairingMap d` via `sqPolyAction_faithful`. -/
theorem milnorPairingMap_injective (d : ℕ) : Function.Injective (milnorPairingMap d) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨a, ha⟩ hzero; apply Subtype.ext
  have hall : ∀ x : MilnorDualSteenrod, milnorPairing a x = 0 := fun x => by
    rw [MvPolynomial.as_sum x, map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [show MvPolynomial.monomial e (MvPolynomial.coeff e x) =
        MvPolynomial.coeff e x • MvPolynomial.monomial e 1 by simp [MvPolynomial.smul_monomial], map_smul]
    by_cases hd : d = milnorMonoDeg e
    · have hmem : MvPolynomial.monomial e 1 ∈ milnorDeg d :=
        Eq.mp (congrArg (fun k => MvPolynomial.monomial e (1 : ZMod 2) ∈ milnorDeg k) hd.symm)
          (monomial_mem_milnorDeg e)
      have h0 : milnorPairing a (MvPolynomial.monomial e 1) = 0 :=
        LinearMap.congr_fun hzero ⟨MvPolynomial.monomial e 1, hmem⟩
      rw [h0, smul_zero]
    · rw [milnorPairing_deg_ne hd ha (monomial_mem_milnorDeg e), smul_zero]
  apply sqPolyAction_faithful a; intro m; ext e
  by_cases hp : IsPow2Mono e
  · choose r hr using hp
    have he : e = Finsupp.equivFunOnFinite.symm fun i => 2 ^ r i := Finsupp.ext fun i => hr i
    rw [he, coeff_sqPolyAction_prodX_pow2, hall, MvPolynomial.coeff_zero]
  · rw [MvPolynomial.coeff_zero]; by_contra hnz
    have hprod_pow2 : ∀ s ∈ (prodX m).support, IsPow2Mono s ∧ ∀ i : Fin m, 1 ≤ s i := fun s hs => by
      have hp1 : prodX m = MvPolynomial.monomial (leadExp m []) 1 := by
        rw [prodX, monomial_one_eq_prod]
        exact Finset.prod_congr rfl fun i _ => by rw [leadExp_apply, leadExpFun_nil, pow_one]
      rw [hp1, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
      split_ifs at hs with h
      · subst h; exact ⟨fun _ => ⟨0, by rw [leadExp_apply, leadExpFun_nil]; rfl⟩,
          fun _ => by rw [leadExp_apply, leadExpFun_nil]⟩
      · exact absurd rfl hs
    exact hp (sqPolyAction_pow2_ge a 1 (prodX m) hprod_pow2 e (MvPolynomial.mem_support_iff.mpr hnz)).1

/-- **Milnor Dual Hopf Pairing Theorem:** in every degree `d`, the pairing map
`𝒜_d →ₗ Dual((𝒜_*)_d)` is bijective, and multiplication in `𝒜` dualizes to `milnorCoprod`. -/
theorem milnorDual_hopf_pairing (d : ℕ) :
    Function.Bijective (milnorPairingMap d) ∧
    (∀ (a b : SteenrodAlgebra) (x : MilnorDualSteenrod),
      milnorPairing (a * b) x = milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (milnorCoprod x)) := by
  refine ⟨?_, milnorPairing_mul_left⟩
  let e1 : steenrodDeg d ≃ (AdmissibleSeqOfDeg d → ZMod 2) := (admissibleBasis d).equivFun.toEquiv
  let e2 : Module.Dual (ZMod 2) (milnorDeg d) ≃ (AdmissibleSeqOfDeg d → ZMod 2) :=
    ((milnorBasis d).constr (ZMod 2)).symm.toEquiv.trans
      (Equiv.arrowCongr (admissibleEquivMilnorMono d).symm (Equiv.refl (ZMod 2)))
  let g : (AdmissibleSeqOfDeg d → ZMod 2) → (AdmissibleSeqOfDeg d → ZMod 2) :=
    e2 ∘ milnorPairingMap d ∘ e1.symm
  have hginj : Function.Injective g :=
    e2.injective.comp ((milnorPairingMap_injective d).comp e1.symm.injective)
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
  have hcomp : milnorPairingMap d = e2.symm ∘ g ∘ e1 := by
    funext x; simp [g]
  rw [hcomp]
  exact e2.symm.bijective.comp (hgbij.comp e1.bijective)

/-! ### Part 3: Concrete Low-Degree Non-Vacuous Sanity Check -/

/-- Sanity check on `Sq¹`, `Sq²`, `Sq³`, `Sq² Sq¹`, `ξ₁`, `ξ₂`, `ξ₁³`. -/
theorem sanity_milnor_pairing :
    milnorPairing (sqGen 1) (xiGen 1) = 1 ∧
    milnorPairing (sqGen 2) (xiGen 1) = 0 ∧
    milnorPairing (sqGen 2) (xiGen 1 ^ 2) = 1 ∧
    milnorPairing (sqGen 3) (xiGen 2) = 0 ∧
    milnorPairing (sqGen 2 * sqGen 1) (xiGen 2) = 1 ∧
    milnorPairing (sqGen 3) (xiGen 1 ^ 3) = 1 ∧
    milnorPairing (sqGen 2 * sqGen 1) (xiGen 1 ^ 3) = 1 := by
  have h11 : milnorPairing (sqGen 1) (xiGen 1) = 1 := by
    rw [milnorPairing_xiGen, sqPolyAction_sqGen, sqPolyOp_X]
    have hX2 : (MvPolynomial.X (0 : Fin 1) ^ 2 : PolyMod2 1) =
        MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp [hX2, MvPolynomial.coeff_monomial]
  have h21 : milnorPairing (sqGen 2) (xiGen 1) = 0 := by
    rw [milnorPairing_xiGen, sqPolyAction_sqGen, sqPolyOp_X]; simp
  have h32 : milnorPairing (sqGen 3) (xiGen 2) = 0 := by
    rw [milnorPairing_xiGen, sqPolyAction_sqGen, sqPolyOp_X]; simp
  have h2_12 : milnorPairing (sqGen 2) (xiGen 1 ^ 2) = 1 := by
    rw [pow_two, milnorPairing_mul_right, sanity_steenrod_coprod_low.2, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, milnorPairingTensor_tmul,
      milnorPairingTensor_tmul, milnorPairingTensor_tmul, h11, h21]; simp
  have h2_0 : milnorPairing (sqGen 2) 1 = 0 := by rw [milnorPairing_one, steenrodCounit_sqGen]; decide
  have h21_2 : milnorPairing (sqGen 2 * sqGen 1) (xiGen 2) = 1 := by
    rw [milnorPairing_mul_left, sanity_milnor_dual.2.2.2.2.1, map_add, map_add,
      milnorPairingTensor_tmul, milnorPairingTensor_tmul, milnorPairingTensor_tmul, h11, h2_12, h2_0]
    have h2_2 : milnorPairing (sqGen 2) (xiGen 2) = 0 := by
      rw [milnorPairing_xiGen, sqPolyAction_sqGen, sqPolyOp_X]; simp
    simp [h2_2]
  have hxi12_mem : xiGen 1 ^ 2 ∈ milnorDeg 2 := by
    rw [pow_two, xiGen_succ, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
    have hd : milnorMonoDeg (Finsupp.single 0 2) = 2 := by
      rw [milnorMonoDeg, Finsupp.sum_single_index (zero_mul _)]; rfl
    exact Eq.mp (congrArg (fun k => MvPolynomial.monomial (Finsupp.single 0 2) (1 : ZMod 2) ∈ milnorDeg k) hd)
      (monomial_mem_milnorDeg (Finsupp.single 0 2))
  have h1_12 : milnorPairing (sqGen 1) (xiGen 1 ^ 2) = 0 :=
    milnorPairing_deg_ne (by decide) (sqGen_mem_steenrodDeg 1) hxi12_mem
  have h3_13 : milnorPairing (sqGen 3) (xiGen 1 ^ 3) = 1 := by
    rw [show xiGen 1 ^ 3 = xiGen 1 * xiGen 1 ^ 2 by ring, milnorPairing_mul_right,
      steenrodCoprod_sqGen, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sqGen_zero, map_add,
      LinearMap.add_apply, milnorPairingTensor_tmul, h11, h21, h2_12, h1_12]
    have h01 : milnorPairing (1 : SteenrodAlgebra) (xiGen 1) = 0 := by
      rw [milnorPairing_xiGen, map_one, Module.End.one_apply, MvPolynomial.X,
        MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun f => f 0) h; simp at this
    have h31 : milnorPairing (sqGen 3) (xiGen 1) = 0 := by
      rw [milnorPairing_xiGen, sqPolyAction_sqGen, sqPolyOp_X]; simp
    simp [h01, h31]
  have h21_13 : milnorPairing (sqGen 2 * sqGen 1) (xiGen 1 ^ 3) = 1 := by
    rw [milnorPairing_mul_left, map_pow, sanity_milnor_dual.2.2.2.1]
    have hz : ∀ x : MilnorDualSteenrod ⊗[ZMod 2] MilnorDualSteenrod, x + x = 0 := zmod2_add_self_mod
    have hpow2 : (xiGen 1 ⊗ₜ[ZMod 2] (1 : MilnorDualSteenrod) + 1 ⊗ₜ[ZMod 2] xiGen 1) ^ 2 =
        (xiGen 1 ^ 2) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiGen 1 ^ 2) := by
      rw [pow_two, add_mul, mul_add, mul_add]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        show xiGen 1 * xiGen 1 = xiGen 1 ^ 2 by ring]
      rw [add_assoc, ← add_assoc (xiGen 1 ⊗ₜ[ZMod 2] xiGen 1), hz, zero_add]
    have hpow3 : (xiGen 1 ⊗ₜ[ZMod 2] (1 : MilnorDualSteenrod) + 1 ⊗ₜ[ZMod 2] xiGen 1) ^ 3 =
        (xiGen 1 ^ 3) ⊗ₜ[ZMod 2] 1 + (xiGen 1 ^ 2) ⊗ₜ[ZMod 2] xiGen 1 +
          xiGen 1 ⊗ₜ[ZMod 2] (xiGen 1 ^ 2) + 1 ⊗ₜ[ZMod 2] (xiGen 1 ^ 3) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hpow2, add_mul, mul_add, mul_add]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        show xiGen 1 ^ 2 * xiGen 1 = xiGen 1 ^ 3 by ring]
      abel
    rw [hpow3, map_add, map_add, map_add, milnorPairingTensor_tmul, milnorPairingTensor_tmul,
      milnorPairingTensor_tmul, milnorPairingTensor_tmul, h2_12, h11, h21, h1_12, h2_0,
      milnorPairing_one, steenrodCounit_sqGen]
    simp
  exact ⟨h11, h21, h2_12, h32, h21_2, h3_13, h21_13⟩

end SymmetryPhysics.Topology.GeometricBordism
