/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.BorelPageAlgebra

/-!
# Borel's Transgression Theorem over `𝔽₂`

Proves Borel's Transgression Theorem for a first-quadrant multiplicative mod-2 filtered DGA
spectral sequence (`FilteredMod2DGA`) with acyclic total cohomology:

- Given `C : FilteredMod2DGA` with `H^0(C) ≃ₗ 𝔽₂`, `H^{n+1}(C) = 0`, multiplicative
  `E_2^{p,q} ≃ₗ B^p ⊗ F^q`, and a simple system of transgressive generators `{x_i ∈ F^{d_i}}`
  transgressing to `{y_i ∈ B^{d_i+1}}`, constructs a spectral-sequence morphism
  `koszulToDGA : koszulSpecSeq I d → toMod2SpecSeq C` using `BorelPageAlgebra`.
- Applies Zeeman's comparison theorem (`Mod2SpecSeqMorph.zeeman_base_bijective`) to prove
  `borel_transgression_theorem` and `borelPolyEquiv : 𝔽₂[y_i]_p ≃ₗ B^p` in every degree `p`.
- Includes concrete non-vacuous sanity checks: `simpleSystem_polyOneVar` (`{u^{2^k}}` in `𝔽₂[u]`),
  `borel_k2_deg5_two_monomials` (`y_2` and `y_0 y_1` in `H^5(K(ℤ/2, 2); 𝔽₂)`), and
  `oneGenKoszulDGA_acyclic` (an explicit acyclic filtered mod-2 DGA `𝔽₂[y] ⊗ Λ(x)`).
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.BorelSS

open FilteredDGASS
open scoped BigOperators TensorProduct

/-! ### 1. Comparison Morphism and Borel's Transgression Theorem -/

section BorelProof

variable {I : Type u} {C : FilteredMod2DGA.{v}} {B F : GradedCommMod2Alg.{v}}
  {e2 : ∀ p q, C.E 2 p q ≃ₗ[ZMod 2] B.A p ⊗[ZMod 2] F.A q}
  {d : I → ℕ} {x : ∀ i, F.A (d i)} {y : ∀ i, B.A (d i + 1)}

private lemma finsupp_lin_ext {α : Type u} {M : Type v} [AddCommGroup M] [Module (ZMod 2) M]
    (f₁ f₂ : (α →₀ ZMod 2) →ₗ[ZMod 2] M)
    (h : ∀ m, f₁ (Finsupp.single m 1) = f₂ (Finsupp.single m 1)) (z : α →₀ ZMod 2) :
    f₁ z = f₂ z :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun m => LinearMap.ext fun c => by
    change f₁ (Finsupp.single m c) = f₂ (Finsupp.single m c)
    rw [show Finsupp.single m c = c • Finsupp.single m 1 by simp, map_smul, map_smul, h m]) z

private lemma koszulStabilize_zero (r : ℕ) (hp : 0 < r) (hq : 0 + 1 < r)
    (m : KoszulMono I d r 0 0) :
    koszulStabilize I d r 0 0 hp hq (Finsupp.single m 1) = Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1 := by
  unfold koszulStabilize; rw [dif_pos (⟨rfl, rfl⟩ : 0 = 0 ∧ 0 = 0)]
  exact (Finsupp.linearCombination_single (ZMod 2) (1 : ZMod 2) m).trans (one_smul _ _)

private lemma koszulStabilize_symm_zero (r : ℕ) (hp : 0 < r) (hq : 0 + 1 < r) :
    (koszulStabilize I d r 0 0 hp hq).symm (Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1) =
      Finsupp.single ⟨(0, ∅), by simp, by simp, Finsupp.sum_zero_index, Finset.sum_empty⟩ 1 :=
  (koszulStabilize I d r 0 0 hp hq).symm_apply_eq.mpr (koszulStabilize_zero r hp hq _).symm

/-- Construct the comparison morphism `koszulSpecSeq I d → toMod2SpecSeq C`. -/
private def koszulToDGA
    (he2_mul : ∀ {p₁ q₁ p₂ q₂} (u : C.E 2 p₁ q₁) (v : C.E 2 p₂ q₂),
      e2 (p₁ + p₂) (q₁ + q₂) (C.eMul 2 u v) = tensorAlgMul B F (e2 p₁ q₁ u) (e2 p₂ q₂ v))
    (hHpos : ∀ n, Subsingleton (C.Cohomology (n + 1)))
    (ht : TransgressiveSystem C B F e2 d x y) :
    Mod2SpecSeqMorph (koszulSpecSeq I d) (FilteredDGABridge.toMod2SpecSeq C) := by
  classical
  have hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr := pageAlgLaws_of_e2 C B F e2 he2_mul
  let baseE : ∀ (r : ℕ) (hr : 2 ≤ r) {p : ℕ}, PolyMono I (fun i => d i + 1) p → C.E r p 0 :=
    fun r hr p α => baseProj C r p hr ((e2 p 0).symm (polyEval B (fun i => d i + 1) y p (Finsupp.single α 1) ⊗ₜ[ZMod 2] F.one))
  let mapPage : ∀ r p q, KoszulE I d r p q →ₗ[ZMod 2] C.E r p q := fun r p q =>
    if hr : 2 ≤ r then
      Finsupp.linearCombination (ZMod 2) fun m : KoszulMono I d r p q =>
        bidegCast (E := C.E r) (Nat.add_zero p) (Nat.zero_add q)
          (C.eMul r (baseE r hr ⟨m.1.1, m.2.2.2.1⟩) (extProdDeg hlaw ht r hr m.1.2 m.2.2.1 m.2.2.2.2))
    else 0
  have hmap_d : ∀ r p q (hrq : r ≤ q + 1) (z : KoszulE I d r p q),
      mapPage r (p + r) (q + 1 - r) (koszulDiff I d r p q hrq z) = C.dPage r p q hrq (mapPage r p q z) := by
    intro r p q hrq z
    by_cases hr : 2 ≤ r
    · refine finsupp_lin_ext ((mapPage r (p + r) (q + 1 - r)).comp (koszulDiff I d r p q hrq))
        ((C.dPage r p q hrq).comp (mapPage r p q)) (fun m => ?_) z
      simp only [LinearMap.comp_apply, mapPage, dif_pos hr, koszulDiff, Finsupp.linearCombination_single, one_smul, map_sum]
      have hcd : ∀ {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (h1 : r ≤ q₁ + 1) (h2 : r ≤ q₂ + 1) (u : C.E r p₁ q₁),
          C.dPage r p₂ q₂ h2 (bidegCast (E := C.E r) hp hq u) =
            bidegCast (E := C.E r) (congrArg (· + r) hp) (congrArg (fun t => t + 1 - r) hq) (C.dPage r p₁ q₁ h1 u) := by
        rintro _ _ _ _ rfl rfl _ _ _; rfl
      rw [hcd (Nat.add_zero p) (Nat.zero_add q) (by omega) hrq, dPage_eMul C r (by omega),
        dif_neg (by omega), dif_pos hrq, dPage_extProdDeg hlaw ht r hr m.1.2 m.2.2.1 m.2.2.2.2 hrq]
      simp only [zero_add, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdi : d i.1 + 1 = r := (Finset.mem_filter.mp i.2).2
      have hmul_b : baseE r hr (p := p + r) ⟨m.1.1 + Finsupp.single i.1 1, by
            rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), m.2.2.2.1,
              Finsupp.sum_single_index (zero_mul _), one_mul]; exact congrArg (p + ·) hdi⟩ =
          bidegCast (E := C.E r) (by omega) rfl
            (C.eMul r (baseE r hr ⟨m.1.1, m.2.2.2.1⟩)
              (baseProj C r (d i.1 + 1) hr ((e2 (d i.1 + 1) 0).symm (y i.1 ⊗ₜ[ZMod 2] F.one)))) := by
        have hsing : polyEval B (fun j => d j + 1) y (d i.1 + 1)
            (Finsupp.single ⟨Finsupp.single i.1 1, by rw [Finsupp.sum_single_index (zero_mul _), one_mul]⟩ 1) = y i.1 := by
          rw [polyEval_single]; have := B.monoEval_single_one (fun j => d j + 1) y i.1
          have h2 : ∀ (u v : B.Homog) (hu : u.1 = d i.1 + 1) (hv : v.1 = d i.1 + 1), u = v → degCast hu u.2 = degCast hv v.2 := by
            intro _ _ _ _ h; subst h; rfl
          exact h2 _ ⟨d i.1 + 1, y i.1⟩ _ rfl this
        have hpm := polyEval_mul B (fun j => d j + 1) y ⟨m.1.1, m.2.2.2.1⟩
          ⟨Finsupp.single i.1 1, by rw [Finsupp.sum_single_index (zero_mul _), one_mul]⟩
        rw [hsing] at hpm
        have hb2 : (e2 (p + (d i.1 + 1)) 0).symm (polyEval B (fun j => d j + 1) y (p + (d i.1 + 1))
              (Finsupp.single ⟨m.1.1 + Finsupp.single i.1 1, by
                rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), m.2.2.2.1,
                  Finsupp.sum_single_index (zero_mul _), one_mul]⟩ 1) ⊗ₜ[ZMod 2] F.one) =
            C.eMul 2 ((e2 p 0).symm (polyEval B (fun j => d j + 1) y p (Finsupp.single ⟨m.1.1, m.2.2.2.1⟩ 1) ⊗ₜ[ZMod 2] F.one))
              ((e2 (d i.1 + 1) 0).symm (y i.1 ⊗ₜ[ZMod 2] F.one)) := by
          apply (e2 (p + (d i.1 + 1)) 0).injective
          change e2 (p + (d i.1 + 1)) (0 + 0) _ = e2 (p + (d i.1 + 1)) (0 + 0) _
          rw [he2_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, tensorAlgMul_tmul, F.mul_one, hpm]
        dsimp only [baseE]; rw [← baseProj_mul C r hr, ← hb2]
        have : ∀ {p₁ p₂ : ℕ} (hp : p₁ = p₂) (α : PolyMono I (fun j => d j + 1) p₁),
            baseProj C r p₂ hr ((e2 p₂ 0).symm (polyEval B (fun j => d j + 1) y p₂ (Finsupp.single ⟨α.1, α.2.trans hp⟩ 1) ⊗ₜ[ZMod 2] F.one)) =
              bidegCast (E := C.E r) hp rfl (baseProj C r p₁ hr ((e2 p₁ 0).symm (polyEval B (fun j => d j + 1) y p₁ (Finsupp.single α 1) ⊗ₜ[ZMod 2] F.one))) := by
          rintro _ _ rfl _; rfl
        exact this (by omega) ⟨m.1.1 + Finsupp.single i.1 1, by rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), m.2.2.2.1, Finsupp.sum_single_index (zero_mul _), one_mul]⟩
      have hcmL : ∀ {p₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (u : C.E r p₁ 0) (v : C.E r 0 q₂),
          C.eMul r (bidegCast (E := C.E r) hp rfl u) v = bidegCast (E := C.E r) (congrArg (· + 0) hp) rfl (C.eMul r u v) := by
        rintro _ _ _ rfl _ _; rfl
      have hcmR : ∀ {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (u : C.E r p 0) (v : C.E r p₁ q₁),
          C.eMul r u (bidegCast (E := C.E r) hp hq v) =
            bidegCast (E := C.E r) (congrArg (p + ·) hp) (congrArg (0 + ·) hq) (C.eMul r u v) := by
        rintro _ _ _ _ rfl rfl _ _; rfl
      have hcongr : ∀ {S₁ S₂ : Finset I} (_ : S₁ = S₂) (h1 : ∀ j ∈ S₁, r ≤ d j + 1) (h2 : ∀ j ∈ S₂, r ≤ d j + 1)
          {q₁ q₂ : ℕ} (hq1 : ∑ j ∈ S₁, d j = q₁) (hq2 : ∑ j ∈ S₂, d j = q₂)
          (u1 : C.E r p 0) (u2 : C.E r (d i.1 + 1) 0)
          (hp1 : p + (d i.1 + 1) + 0 = p + r) (hq1' : 0 + 0 + q₁ = q + 1 - r)
          (hp2 : p + (d i.1 + 1 + 0) = p + r) (hq2' : 0 + (0 + q₂) = q + 1 - r),
          bidegCast (E := C.E r) hp1 hq1' (C.eMul r (C.eMul r u1 u2) (extProdDeg hlaw ht r hr S₁ h1 hq1)) =
            bidegCast (E := C.E r) hp2 hq2' (C.eMul r u1 (C.eMul r u2 (extProdDeg hlaw ht r hr S₂ h2 hq2))) := by
        rintro _ _ rfl _ _ _ _ rfl rfl u1 u2 _ _ _ _
        rw [← (hlaw r hr).mul_assoc u1 u2 _, bidegCast_trans]
      dsimp only [koszulStep]; rw [hmul_b, hcmL, hcmR, bidegCast_trans, bidegCast_trans, bidegCast_trans]
      exact hcongr (Finset.ext fun _ => by simp only [Finset.mem_erase]) _ _ _ _ _ _ _ _ _ _
    · simp [mapPage, dif_neg hr]
  have hmap_succ : ∀ r p q (hr : 2 ≤ r) (z : KoszulE I d (r + 1) p q),
      (FilteredDGABridge.toMod2SpecSeq C).succEquiv r p q hr (mapPage (r + 1) p q z) =
        mapPageHomology mapPage hmap_d r p q ((koszulSpecSeq I d).succEquiv r p q hr z) := by
    intro r p q hr z
    let lhsL : KoszulE I d (r + 1) p q →ₗ[ZMod 2] (FilteredDGABridge.toMod2SpecSeq C).Homology r p q :=
      ((FilteredDGABridge.toMod2SpecSeq C).succEquiv r p q hr).toLinearMap.comp (mapPage (r + 1) p q)
    let rhsL : KoszulE I d (r + 1) p q →ₗ[ZMod 2] (FilteredDGABridge.toMod2SpecSeq C).Homology r p q :=
      (mapPageHomology mapPage hmap_d r p q).comp ((koszulSpecSeq I d).succEquiv r p q hr).toLinearMap
    refine finsupp_lin_ext lhsL rhsL (fun m => ?_) z
    have hext_lift : ∀ (S : Finset I) (hS : ∀ i ∈ S, r + 1 ≤ d i + 1) (q' : ℕ) (hq' : ∑ i ∈ S, d i = q'),
        SuccLift C r hr (extProdDeg hlaw ht (r + 1) (by omega) S hS hq')
          (extProdDeg hlaw ht r hr S (fun i hi => le_trans (Nat.le_succ r) (hS i hi)) hq') := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro _ q' hq'; rw [Finset.sum_empty] at hq'; subst hq'
        rw [extProdDeg_empty hlaw ht (r + 1) (by omega), extProdDeg_empty hlaw ht r hr]
        exact succLift_baseProj C hr _
      | insert a S ha ih =>
        intro hS q' hq'
        rw [extProdDeg_insert hlaw ht (r + 1) (by omega) ha hS hq', extProdDeg_insert hlaw ht r hr ha _ hq']
        exact succLift_cast C hr rfl _ (succLift_mul C hr (succLift_mk C hr ⟨(ht.rep a).1, C.Z_antitone_r (hS a (Finset.mem_insert_self a S)) _ _ (ht.rep a).2⟩)
          (ih (fun i hi => hS i (Finset.mem_insert_of_mem hi)) _ rfl))
    have hlift := succLift_cast C hr (Nat.add_zero p) (Nat.zero_add q)
      (succLift_mul C hr
        (succLift_baseProj C hr ((e2 p 0).symm (polyEval B (fun i => d i + 1) y p (Finsupp.single ⟨m.1.1, m.2.2.2.1⟩ 1) ⊗ₜ[ZMod 2] F.one)))
        (hext_lift m.1.2 m.2.2.1 q m.2.2.2.2))
    rcases hlift with ⟨_, heq⟩
    change (FilteredDGABridge.toMod2SpecSeq C).succEquiv r p q hr (mapPage (r + 1) p q (Finsupp.single m 1)) =
      mapPageHomology mapPage hmap_d r p q ((koszulSpecSeq I d).succEquiv r p q hr (Finsupp.single m 1))
    simp only [mapPage, dif_pos (show 2 ≤ r + 1 by omega), Finsupp.linearCombination_single, one_smul]
    rw [heq]
    change Submodule.Quotient.mk _ =
      Submodule.Quotient.mk (⟨mapPage r p q (koszulIncl I d r p q (Finsupp.single m 1)), _⟩ :
        (FilteredDGABridge.toMod2SpecSeq C).kerD r p q)
    congr 1; apply Subtype.ext
    simp only [koszulIncl, mapPage, dif_pos hr, Finsupp.linearCombination_single, one_smul]; rfl
  let mapInf : ∀ p q, KoszulEInf.{u} p q →ₗ[ZMod 2] C.AssocGraded p q := fun p q =>
    if _ : p = 0 ∧ q = 0 then
      ((C.convergenceEquiv (r := 2) (by omega) (by omega)).toLinearMap.comp (mapPage 2 p q)).comp
        (koszulStabilize I d 2 p q (by omega) (by omega)).symm.toLinearMap
    else 0
  have hsub_pos : ∀ p q, ¬ (p = 0 ∧ q = 0) → Subsingleton (C.AssocGraded p q) := fun p q h0 => by
    have : Subsingleton (C.Cohomology (p + q)) := by
      obtain ⟨k, hk⟩ : ∃ k, p + q = k + 1 := ⟨p + q - 1, by omega⟩; rw [hk]; exact hHpos k
    exact ⟨fun a b => Quotient.inductionOn' a fun u => Quotient.inductionOn' b fun v => by
      congr 1; exact Subtype.ext (Subsingleton.elim _ _)⟩
  have hmap_stab : ∀ r p q (hr : 2 ≤ r) (hp : p < r) (hq : q + 1 < r) (z : KoszulE I d r p q),
      C.convergenceEquiv hp hq (mapPage r p q z) = mapInf p q (koszulStabilize I d r p q hp hq z) := by
    intro r p q hr hp hq z
    by_cases h0 : p = 0 ∧ q = 0
    · rcases h0 with ⟨rfl, rfl⟩
      refine finsupp_lin_ext ((C.convergenceEquiv (r := r) hp hq).toLinearMap.comp (mapPage r 0 0))
        ((mapInf 0 0).comp (koszulStabilize I d r 0 0 hp hq).toLinearMap) (fun m => ?_) z
      change C.convergenceEquiv (r := r) hp hq (mapPage r 0 0 (Finsupp.single m 1)) =
        mapInf 0 0 (koszulStabilize I d r 0 0 hp hq (Finsupp.single m 1))
      have hm0 : m.1 = (0, ∅) := Prod.ext
        (Finsupp.ext fun i => by
          by_contra hne
          have hle : 1 * (d i + 1) ≤ m.1.1 i * (d i + 1) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne))
          have hsum : m.1.1 i * (d i + 1) ≤ m.1.1.sum fun j k => k * (d j + 1) :=
            Finset.single_le_sum (f := fun j => m.1.1 j * (d j + 1)) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hne)
          rw [m.2.2.2.1] at hsum; omega)
        (Finset.ext fun i => by
          simp only [Finset.notMem_empty, iff_false]; intro hi
          have h1 := m.2.2.1 i hi
          have h2 : d i ≤ ∑ j ∈ m.1.2, d j := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi
          rw [m.2.2.2.2] at h2; omega)
      have hconv_base : ∀ (u : C.E 2 0 0), C.convergenceEquiv (r := r) hp hq (baseProj C r 0 hr u) =
          C.convergenceEquiv (r := 2) (by omega) (by omega) u := fun u =>
        Quotient.inductionOn' u fun _ => rfl
      have hval : ∀ (r' : ℕ) (hr' : 2 ≤ r') (m' : KoszulMono I d r' 0 0) (hm' : m'.1 = (0, ∅)),
          mapPage r' 0 0 (Finsupp.single m' 1) = baseProj C r' 0 hr' ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one)) := by
        intro r' hr' m' hm'
        simp only [mapPage, dif_pos hr', Finsupp.linearCombination_single, one_smul, bidegCast_rfl]
        have hα0 : m'.1.1 = 0 := congrArg Prod.fst hm'; have hS0 : m'.1.2 = ∅ := congrArg Prod.snd hm'
        have hb : baseE r' hr' ⟨m'.1.1, m'.2.2.2.1⟩ = baseProj C r' 0 hr' ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one)) := by
          dsimp only [baseE]; congr 2; congr 1; rw [polyEval_single]
          have h2 : ∀ (u v : B.Homog) (hu : u.1 = 0) (hv : v.1 = 0), u = v → degCast hu u.2 = degCast hv v.2 := by
            intro _ _ _ _ h; subst h; rfl
          exact h2 (B.monoEval (fun j => d j + 1) y m'.1.1) ⟨0, B.one⟩ _ rfl (by rw [hα0, B.monoEval_zero]; rfl)
        have he : extProdDeg hlaw ht r' hr' m'.1.2 m'.2.2.1 m'.2.2.2.2 =
            baseProj C r' 0 hr' ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one)) := by
          have : ∀ (T : Finset I) (hTeq : T = ∅) (hT : ∀ i ∈ T, r' ≤ d i + 1) (hqT : ∑ i ∈ T, d i = 0),
              extProdDeg hlaw ht r' hr' T hT hqT = baseProj C r' 0 hr' ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one)) := by
            rintro _ rfl _ _; exact extProdDeg_empty hlaw ht r' hr'
          exact this _ hS0 _ _
        rw [hb, he, (hlaw r' hr').mul_one]
      simp only [mapInf, dif_pos (⟨rfl, rfl⟩ : 0 = 0 ∧ 0 = 0), LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [koszulStabilize_zero r hp hq m, koszulStabilize_symm_zero 2 (by omega) (by omega),
        hval r hr m hm0, hval 2 (le_refl 2) _ rfl, hconv_base, baseProj_two]
    · have := hsub_pos p q h0; exact Subsingleton.elim _ _
  exact ⟨mapPage, hmap_d, hmap_succ, mapInf, hmap_stab⟩

/-- **Borel Transgression Theorem over `𝔽₂`:** if `C : FilteredMod2DGA` has acyclic total
cohomology (`H^0(C) ≃ₗ 𝔽₂`, `H^n(C) = 0` for `n > 0`), multiplicative `E_2^{p,q} ≃ₗ B^p ⊗ F^q`,
and `F^*` has a simple system of transgressive generators `{x_i}` transgressing to `{y_i ∈ B^{d_i+1}}`,
then `polyEval B (d · + 1) y p : 𝔽₂[y_i]_p →ₗ B.A p` is bijective in every degree `p`. -/
theorem borel_transgression_theorem
    (he2_mul : ∀ {p₁ q₁ p₂ q₂} (u : C.E 2 p₁ q₁) (v : C.E 2 p₂ q₂),
      e2 (p₁ + p₂) (q₁ + q₂) (C.eMul 2 u v) = tensorAlgMul B F (e2 p₁ q₁ u) (e2 p₂ q₂ v))
    (eH0 : C.Cohomology 0 ≃ₗ[ZMod 2] ZMod 2)
    (hHpos : ∀ n, Subsingleton (C.Cohomology (n + 1)))
    (hsys : SimpleSystemOfGenerators F d x)
    (ht : TransgressiveSystem C B F e2 d x y) :
    ∀ p, Function.Bijective (polyEval B (fun i => d i + 1) y p) := by
  classical
  let f := koszulToDGA (I := I) he2_mul hHpos ht
  have h2 : ∀ p q (z : KoszulE I d 2 p q),
      e2 p q (f.map 2 p q z) =
        TensorProduct.map (polyEval B (fun i => d i + 1) y p) (extEvalLin F d x q)
          (koszulE2Equiv I d hsys.deg_pos p q z) := by
    intro p q z
    refine finsupp_lin_ext ((e2 p q).toLinearMap.comp (f.map 2 p q))
      ((TensorProduct.map (polyEval B (fun i => d i + 1) y p) (extEvalLin F d x q)).comp
        (koszulE2Equiv I d hsys.deg_pos p q).toLinearMap) (fun m => ?_) z
    change e2 p q (f.map 2 p q (Finsupp.single m 1)) =
      TensorProduct.map (polyEval B (fun i => d i + 1) y p) (extEvalLin F d x q)
        (koszulE2Equiv I d hsys.deg_pos p q (Finsupp.single m 1))
    have he2_ext : ∀ (S : Finset I) (hS : ∀ i ∈ S, 2 ≤ d i + 1) (q' : ℕ) (hq' : ∑ i ∈ S, d i = q'),
        e2 0 q' (extProdDeg (pageAlgLaws_of_e2 C B F e2 he2_mul) ht 2 (le_refl 2) S hS hq') =
          B.one ⊗ₜ[ZMod 2] extEvalLin F d x q' (Finsupp.single ⟨S, hq'⟩ 1) := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro _ q' hq'; rw [Finset.sum_empty] at hq'; subst hq'
        rw [extProdDeg_empty, baseProj_two, LinearEquiv.apply_symm_apply, extEvalLin_single]; rfl
      | insert a S ha ih =>
        intro hS q' hq'
        rw [extProdDeg_insert (pageAlgLaws_of_e2 C B F e2 he2_mul) ht 2 (le_refl 2) ha hS hq']
        have he2_c : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (u : C.E 2 0 q₁),
            e2 0 q₂ (bidegCast (E := C.E 2) rfl hq u) =
              TensorProduct.map LinearMap.id (degCastEquiv hq).toLinearMap (e2 0 q₁ u) := by
          rintro _ _ rfl _; simp [degCastEquiv]
        rw [he2_c]
        change TensorProduct.map LinearMap.id _ (e2 (0 + 0) (d a + ∑ i ∈ S, d i) _) = _
        rw [he2_mul, show genPage ht 2 a _ = C.pageMk 2 0 (0 + d a) ⟨(ht.rep a).1, _⟩ from rfl,
          ht.rep_e2 a, ih _ _ rfl, tensorAlgMul_tmul, B.mul_one]
        have hdcF : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : F.A m₁), degCastEquiv h u = degCast h u := by rintro _ _ rfl _; rfl
        have hdt : ∀ {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₃) (u : F.A m₁),
            degCast h2 (degCast h1 u) = degCast (h1.trans h2) u := by rintro _ _ _ rfl rfl _; rfl
        rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, hdcF]
        congr 1; rw [extEvalLin_single, extEvalLin_single]
        have hm : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : F.A (d a)) (v : F.A m₁),
            F.mul u (degCast h v) = degCast (congrArg (d a + ·) h) (F.mul u v) := by rintro _ _ rfl _ _; rfl
        have h2 : ∀ (u v : F.Homog) (hu : u.1 = q') (hv : v.1 = q'), u = v → degCast hu u.2 = degCast hv v.2 := by
          intro _ _ _ _ h; subst h; rfl
        rw [hm, hdt]
        exact h2 ⟨d a + (F.extEval d x S).1, F.mul (x a) (F.extEval d x S).2⟩ (F.extEval d x (insert a S)) _ _
          (by unfold GradedCommMod2Alg.extEval; rw [Finset.prod_insert ha]; rfl)
    have he2_c : ∀ {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (u : C.E 2 p₁ q₁),
        e2 p₂ q₂ (bidegCast (E := C.E 2) hp hq u) =
          TensorProduct.map (degCastEquiv hp).toLinearMap (degCastEquiv hq).toLinearMap (e2 p₁ q₁ u) := by
      rintro _ _ _ _ rfl rfl _; simp [degCastEquiv]
    have hf2m : f.map 2 p q (Finsupp.single m 1) =
        bidegCast (E := C.E 2) (Nat.add_zero p) (Nat.zero_add q)
          (C.eMul 2 (baseProj C 2 p (le_refl 2) ((e2 p 0).symm (polyEval B (fun i => d i + 1) y p (Finsupp.single ⟨m.1.1, m.2.2.2.1⟩ 1) ⊗ₜ[ZMod 2] F.one)))
            (extProdDeg (pageAlgLaws_of_e2 C B F e2 he2_mul) ht 2 (le_refl 2) m.1.2 m.2.2.1 m.2.2.2.2)) := by
      dsimp only [f, koszulToDGA]; rw [dif_pos (le_refl 2)]
      change (Finsupp.linearCombination (ZMod 2) (M := C.E 2 p q) _) (Finsupp.single m 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
    rw [hf2m, he2_c, he2_mul, baseProj_two, LinearEquiv.apply_symm_apply, he2_ext, tensorAlgMul_tmul]
    have hdcB : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : B.A m₁), degCastEquiv h u = degCast h u := by rintro _ _ rfl _; rfl
    have hdcF : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : F.A m₁), degCastEquiv h u = degCast h u := by rintro _ _ rfl _; rfl
    have hke : koszulE2Equiv I d hsys.deg_pos p q (Finsupp.single m 1) =
        Finsupp.single ⟨m.1.1, m.2.2.2.1⟩ 1 ⊗ₜ[ZMod 2] Finsupp.single ⟨m.1.2, m.2.2.2.2⟩ 1 :=
      (Finsupp.linearCombination_single (ZMod 2) (1 : ZMod 2) m).trans (one_smul _ _)
    rw [hke, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      hdcB, hdcF, B.mul_one, F.one_mul]; rfl
  have eF0 : ExtDeg I d 0 ≃ₗ[ZMod 2] ZMod 2 := by
    have huniq : ∀ S : ExtMono I d 0, S = ⟨∅, Finset.sum_empty⟩ := fun S => Subtype.ext <|
      Finset.ext fun i => by
        simp only [Finset.notMem_empty, iff_false]; intro hi
        have := hsys.deg_pos i; have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi
        rw [S.2] at *; omega
    exact LinearEquiv.ofLinearMap (Finsupp.linearCombination (ZMod 2) fun _ => (1 : ZMod 2))
      (LinearMap.smulRight LinearMap.id (Finsupp.single ⟨∅, Finset.sum_empty⟩ (1 : ZMod 2)))
      (LinearMap.ext fun c => by simp)
      (Finsupp.lhom_ext' fun S => LinearMap.ext fun c => by rw [huniq S]; simp [Finsupp.smul_single])
  have hInf : ∀ p q, Function.Bijective (f.mapInf p q) := fun p q => by
    by_cases h0 : p = 0 ∧ q = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have eA0 : C.AssocGraded 0 0 ≃ₗ[ZMod 2] ZMod 2 := by
        have hF0 : C.filtCohomology 0 0 = ⊤ := eq_top_iff.mpr fun z _ => Quotient.inductionOn' z fun w =>
          ⟨w, by simp [C.F_zero], rfl⟩
        have hF1 : C.filtCohomology 1 0 = ⊥ := eq_bot_iff.mpr fun z hz => by
          rcases hz with ⟨w, hw, rfl⟩
          have hw0 : w.1 = 0 := C.eq_zero_of_mem_F_of_lt (by omega) hw
          change C.cohomologyMk 0 w = 0; rw [show w = 0 from Subtype.ext hw0, map_zero]
        let Q := Submodule.comap (C.filtCohomology 0 0).subtype (C.filtCohomology 1 0)
        have hQ : Q = ⊥ := eq_bot_iff.mpr fun z hz => by
          have : z.1 ∈ C.filtCohomology 1 0 := hz; rw [hF1, Submodule.mem_bot] at this; exact Subtype.ext this
        exact ((Submodule.quotEquivOfEq _ _ hQ).trans (Submodule.quotEquivOfEqBot _ rfl)).trans
          (((LinearEquiv.ofEq _ _ hF0).trans Submodule.topEquiv).trans eH0)
      have hne : eA0 (f.mapInf 0 0 (Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1)) ≠ 0 := by
        intro h0'; have h1 : f.mapInf 0 0 (Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1) = 0 := eA0.injective (h0'.trans (map_zero eA0).symm)
        have hunit0 : (e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one) = 0 := by
          have : C.convergenceEquiv (r := 2) (p := 0) (q := 0) (by omega) (by omega)
              (f.map 2 0 0 ((koszulStabilize I d 2 0 0 (by omega) (by omega)).symm (Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1))) = 0 :=
            (f.map_stabilize 2 0 0 (le_refl 2) (by omega) (by omega) _).trans
              ((congrArg (f.mapInf 0 0) ((koszulStabilize I d 2 0 0 (by omega) (by omega)).apply_symm_apply _)).trans h1)
          have h2' := (C.convergenceEquiv (r := 2) (p := 0) (q := 0) (by omega) (by omega)).injective (this.trans (map_zero _).symm)
          rw [koszulStabilize_symm_zero 2 (by omega) (by omega)] at h2'
          have hf2 : e2 0 0 (f.map 2 0 0 (Finsupp.single ⟨(0, ∅), by simp, by simp, Finsupp.sum_zero_index, Finset.sum_empty⟩ 1)) =
              B.one ⊗ₜ[ZMod 2] F.one := by
            rw [h2 0 0]; simp [koszulE2Equiv, polyEval_single, extEvalLin_single]; rfl
          apply (e2 0 0).injective; rw [LinearEquiv.apply_symm_apply, map_zero, ← hf2, h2', map_zero]
        have hbf0 : B.one ⊗ₜ[ZMod 2] F.one = (0 : B.A 0 ⊗[ZMod 2] F.A 0) := by
          have := congrArg (e2 0 0) hunit0; rwa [LinearEquiv.apply_symm_apply, map_zero] at this
        have hsub : Subsingleton (B.A 0 ⊗[ZMod 2] F.A 0) := ⟨fun u v => by
          have hz : ∀ w : B.A 0 ⊗[ZMod 2] F.A 0, w = 0 := fun w => by
            induction w using TensorProduct.induction_on with
            | zero => rfl
            | add _ _ h1 h2 => rw [h1, h2, add_zero]
            | tmul b f' =>
              have h0b := congrArg (fun t => tensorAlgMul B F t (b ⊗ₜ[ZMod 2] f')) hbf0
              have hb1 : B.mul B.one b = b := B.one_mul b
              have hf1 : F.mul F.one f' = f' := F.one_mul f'
              rw [tensorAlgMul_tmul, hb1, hf1, map_zero, LinearMap.zero_apply] at h0b
              exact h0b
          rw [hz u, hz v]⟩
        have h01 : (0 : ZMod 2) = 1 := by
          have := Subsingleton.elim (e2 0 0 ((C.convergenceEquiv (r := 2) (p := 0) (q := 0) (by omega) (by omega)).symm (eA0.symm 0)))
            (e2 0 0 ((C.convergenceEquiv (r := 2) (p := 0) (q := 0) (by omega) (by omega)).symm (eA0.symm 1)))
          exact eA0.symm.injective ((C.convergenceEquiv (r := 2) (by omega) (by omega)).symm.injective ((e2 0 0).injective this))
        exact zero_ne_one h01
      let g : KoszulEInf.{u} 0 0 →ₗ[ZMod 2] ZMod 2 := eA0.toLinearMap.comp (f.mapInf 0 0)
      have h1 : g (Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1) = 1 :=
        (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hne
      have hg : Function.Bijective g := ⟨fun u v huv => Finsupp.ext fun ⟨a, _⟩ => by
        cases a
        have hu : u = u ⟨PUnit.unit, rfl, rfl⟩ • Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1 := by
          ext ⟨x, _⟩; cases x; simp
        have hv : v = v ⟨PUnit.unit, rfl, rfl⟩ • Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1 := by
          ext ⟨x, _⟩; cases x; simp
        rw [hu, hv, LinearMap.map_smul g, LinearMap.map_smul g, h1] at huv; simpa using huv,
        fun c => ⟨c • Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ 1, by rw [map_smul, h1]; simp⟩⟩
      exact ⟨fun u v huv => hg.1 (congrArg eA0 huv),
        fun w => let ⟨u, hu⟩ := hg.2 (eA0 w); ⟨u, eA0.injective hu⟩⟩
    · have hsub1 : Subsingleton ((koszulSpecSeq I d).EInf p q) := ⟨fun a b => Finsupp.ext fun h => (h0 h.2).elim⟩
      have hsub2 : Subsingleton ((FilteredDGABridge.toMod2SpecSeq C).EInf p q) := by
        have : Subsingleton (C.Cohomology (p + q)) := by
          obtain ⟨k, hk⟩ : ∃ k, p + q = k + 1 := ⟨p + q - 1, by omega⟩; rw [hk]; exact hHpos k
        exact ⟨fun a b => Quotient.inductionOn' a fun u => Quotient.inductionOn' b fun v => by
          congr 1; exact Subtype.ext (Subsingleton.elim _ _)⟩
      exact ⟨fun _ _ _ => @Subsingleton.elim _ hsub1 _ _, fun _ => ⟨0, @Subsingleton.elim _ hsub2 _ _⟩⟩
  exact f.zeeman_base_bijective (koszulE2Equiv I d hsys.deg_pos) e2
    (polyEval B (fun i => d i + 1) y) (extEvalLin F d x) h2 hsys.eval_bijective eF0 hInf

/-- Graded `𝔽₂`-algebra isomorphism `𝔽₂[y_i]_p ≃ₗ B.A p` from Borel's Transgression Theorem. -/
def borelPolyEquiv
    (he2_mul : ∀ {p₁ q₁ p₂ q₂} (u : C.E 2 p₁ q₁) (v : C.E 2 p₂ q₂),
      e2 (p₁ + p₂) (q₁ + q₂) (C.eMul 2 u v) = tensorAlgMul B F (e2 p₁ q₁ u) (e2 p₂ q₂ v))
    (eH0 : C.Cohomology 0 ≃ₗ[ZMod 2] ZMod 2)
    (hHpos : ∀ n, Subsingleton (C.Cohomology (n + 1)))
    (hsys : SimpleSystemOfGenerators F d x)
    (ht : TransgressiveSystem C B F e2 d x y) (p : ℕ) :
    PolyDeg I (fun i => d i + 1) p ≃ₗ[ZMod 2] B.A p :=
  LinearEquiv.ofBijective (polyEval B (fun i => d i + 1) y p)
    (borel_transgression_theorem he2_mul eH0 hHpos hsys ht p)

end BorelProof

/-! ### 2. Concrete Non-Vacuous Sanity Checks -/

section SanityChecks

/-- One-variable polynomial algebra `𝔽₂[u]` with `deg u = 1` as a `GradedCommMod2Alg`. -/
def polyOneVarAlg : GradedCommMod2Alg.{0} where
  A := fun _ => ZMod 2
  one := 1
  mul := { toFun := fun a => { toFun := fun b => a * b, map_add' := mul_add a, map_smul' := fun c b => by simp [smul_eq_mul]; ring },
           map_add' := fun _ _ => LinearMap.ext fun _ => add_mul _ _ _,
           map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_eq_mul]; ring }
  one_mul := fun x => by change degCast (A := fun _ => ZMod 2) _ (1 * x) = x; simp [degCast]
  mul_one := fun x => by change x * 1 = x; ring
  mul_assoc := fun x y z => by change degCast (A := fun _ => ZMod 2) _ (x * y * z) = x * (y * z); simp [degCast, mul_assoc]
  mul_comm := fun x y => by change degCast (A := fun _ => ZMod 2) _ (x * y) = y * x; simp [degCast, mul_comm]

private def binFinset : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
    let S := (binFinset ((n + 1) / 2)).image (· + 1)
    if (n + 1) % 2 = 1 then insert 0 S else S

private lemma sum_two_pow_binFinset (q : ℕ) : ∑ k ∈ binFinset q, 2 ^ k = q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero => simp [binFinset]
    | succ n =>
      unfold binFinset; dsimp only
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      have h0 : 0 ∉ (binFinset ((n + 1) / 2)).image (· + 1) := by simp
      have himg : ∑ k ∈ (binFinset ((n + 1) / 2)).image (· + 1), 2 ^ k = 2 * ((n + 1) / 2) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        calc ∑ x ∈ binFinset ((n + 1) / 2), 2 ^ (x + 1) = ∑ x ∈ binFinset ((n + 1) / 2), 2 * 2 ^ x :=
              Finset.sum_congr rfl fun _ _ => by rw [pow_succ, mul_comm]
          _ = 2 * ∑ x ∈ binFinset ((n + 1) / 2), 2 ^ x := (Finset.mul_sum _ _ _).symm
          _ = 2 * ((n + 1) / 2) := by rw [ih _ hlt]
      split_ifs with hmod
      · rw [Finset.sum_insert h0, pow_zero, himg]; omega
      · rw [himg]; omega

private lemma binFinset_sum_two_pow (S : Finset ℕ) : binFinset (∑ k ∈ S, 2 ^ k) = S := by
  generalize hq : ∑ k ∈ S, 2 ^ k = q
  induction q using Nat.strong_induction_on generalizing S with
  | h q ih =>
    cases q with
    | zero =>
      have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
        have := Finset.single_le_sum (f := fun j => 2 ^ j) (fun _ _ => Nat.zero_le _) hk
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      rw [hS]; simp [binFinset]
    | succ n =>
      let T : Finset ℕ := (S.erase 0).image (· - 1)
      have hS_split : S.erase 0 = T.image (· + 1) := by
        ext k; simp only [T, Finset.mem_erase, Finset.mem_image]
        constructor
        · intro ⟨hk0, hkS⟩; exact ⟨k - 1, ⟨k, ⟨hk0, hkS⟩, rfl⟩, by omega⟩
        · rintro ⟨_, ⟨j, ⟨hj0, hjS⟩, rfl⟩, rfl⟩; exact ⟨by omega, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]⟩
      have hsumT : ∑ k ∈ S.erase 0, 2 ^ k = 2 * ∑ j ∈ T, 2 ^ j := by
        rw [hS_split, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ, mul_comm]
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      unfold binFinset; dsimp only
      by_cases h0 : 0 ∈ S
      · have htot : 1 + 2 * ∑ j ∈ T, 2 ^ j = n + 1 := by
          have he := Finset.add_sum_erase S (fun j => 2 ^ j) h0
          rw [pow_zero, hsumT, hq] at he; omega
        have hmod : (n + 1) % 2 = 1 := by omega
        have hdiv : (n + 1) / 2 = ∑ j ∈ T, 2 ^ j := by omega
        rw [if_pos hmod, hdiv, ih _ (hdiv ▸ hlt) T rfl, ← hS_split, Finset.insert_erase h0]
      · have htot : 2 * ∑ j ∈ T, 2 ^ j = n + 1 := by rw [← hsumT, Finset.erase_eq_of_notMem h0, hq]
        have hmod : ¬ (n + 1) % 2 = 1 := by omega
        have hdiv : (n + 1) / 2 = ∑ j ∈ T, 2 ^ j := by omega
        rw [if_neg hmod, hdiv, ih _ (hdiv ▸ hlt) T rfl, ← hS_split, Finset.erase_eq_of_notMem h0]

/-- Sanity check 1: `{u^{2^k} : k ∈ ℕ}` is a `SimpleSystemOfGenerators` of `𝔽₂[u]`, modelling
`H^*(K(ℤ/2, 1); 𝔽₂) = 𝔽₂[ι₁]` with transgressive generators `ι₁^{2^k}` of degree `2^k`. -/
theorem simpleSystem_polyOneVar :
    SimpleSystemOfGenerators polyOneVarAlg (fun k : ℕ => 2 ^ k) (fun _ => (1 : ZMod 2)) where
  deg_pos k := Nat.two_pow_pos k
  eval_bijective q := by
    let u : ∀ k : ℕ, polyOneVarAlg.A (2 ^ k) := fun _ => (1 : ZMod 2)
    let S0 : ExtMono ℕ (fun k => 2 ^ k) q := ⟨binFinset q, sum_two_pow_binFinset q⟩
    have huniq : ∀ S : ExtMono ℕ (fun k => 2 ^ k) q, S = S0 := fun S =>
      Subtype.ext (by rw [← binFinset_sum_two_pow S.1, S.2])
    have heval1 : ∀ S : ExtMono ℕ (fun k => 2 ^ k) q,
        extEvalLin polyOneVarAlg (fun k => 2 ^ k) u q (Finsupp.single S 1) = (1 : ZMod 2) := fun S => by
      rw [extEvalLin_single]
      have hprod : ∀ T : Finset ℕ, (polyOneVarAlg.extEval (fun k => 2 ^ k) u T).2 = (1 : ZMod 2) := fun T => by
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a T ha ih =>
          have hins : polyOneVarAlg.extEval (fun k => 2 ^ k) u (insert a T) =
              ⟨2 ^ a, u a⟩ * polyOneVarAlg.extEval (fun k => 2 ^ k) u T := by
            unfold GradedCommMod2Alg.extEval; exact Finset.prod_insert ha
          rw [hins]
          let v : ZMod 2 := (polyOneVarAlg.extEval (fun k => 2 ^ k) u T).2
          change (1 : ZMod 2) * v = 1; rw [show v = 1 from ih, one_mul]
      have hcast : ∀ {a b : ℕ} (h : a = b) (z : polyOneVarAlg.A a),
          degCast (A := polyOneVarAlg.A) h z = (z : ZMod 2) := by rintro _ _ rfl _; rfl
      rw [hcast, hprod]
    refine ⟨fun f g hfg => Finsupp.ext fun S => by
      have hf : f = f S0 • Finsupp.single S0 1 := by ext T; rw [huniq T]; simp
      have hg : g = g S0 • Finsupp.single S0 1 := by ext T; rw [huniq T]; simp
      rw [hf, hg, map_smul, map_smul] at hfg
      change f S0 • extEvalLin polyOneVarAlg (fun k => 2 ^ k) u q (Finsupp.single S0 1) =
        g S0 • extEvalLin polyOneVarAlg (fun k => 2 ^ k) u q (Finsupp.single S0 1) at hfg
      rw [heval1] at hfg
      have h1 : f S0 • (1 : ZMod 2) = g S0 • (1 : ZMod 2) := hfg
      rw [huniq S]; simpa using h1,
      fun c : ZMod 2 => ⟨c • Finsupp.single S0 1, by
        rw [map_smul]
        change c • extEvalLin polyOneVarAlg (fun k => 2 ^ k) u q (Finsupp.single S0 1) = c
        rw [heval1]; exact mul_one c⟩⟩

/-- Sanity check 2: on the Borel target `𝔽₂[y_0, y_1, …]` with `|y_k| = 2^k + 1` (the cohomology
`H^*(K(ℤ/2, 2); 𝔽₂)`), degree 5 has at least two distinct basis monomials (`y_2` and `y_0 y_1`). -/
theorem borel_k2_deg5_two_monomials :
    ∃ m₁ m₂ : PolyMono ℕ (fun k => 2 ^ k + 1) 5, m₁ ≠ m₂ := by
  let m₁ : PolyMono ℕ (fun k => 2 ^ k + 1) 5 :=
    ⟨Finsupp.single 2 1, by rw [Finsupp.sum_single_index (zero_mul _)]; decide⟩
  let m₂ : PolyMono ℕ (fun k => 2 ^ k + 1) 5 :=
    ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by
      rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]; decide⟩
  refine ⟨m₁, m₂, fun h => ?_⟩
  have h0 := congrArg (fun m => m.1 2) h; simp [m₁, m₂] at h0

/-- Sanity check 3: concrete acyclic filtered mod-2 DGA `𝔽₂[y] ⊗ Λ(x)` (`|y| = 2`, `|x| = 1`,
`d(y^k) = 0`, `d(y^k x) = y^{k+1}`, filtration `F^p A^n = ⊤` iff `p ≤ 2 * (n / 2)`) satisfying
the acyclicity hypotheses of `borel_transgression_theorem` non-vacuously. -/
def oneGenKoszulDGA : FilteredMod2DGA.{0} where
  A := fun _ => ZMod 2
  d := fun n => if n % 2 = 1 then LinearMap.id else 0
  d_d := fun n x => by by_cases h : n % 2 = 1 <;> simp [h, Nat.add_mod]
  mul := fun {m n} => if m % 2 = 1 ∧ n % 2 = 1 then 0 else polyOneVarAlg.mul (m := m) (n := n)
  F := fun p n => if p ≤ 2 * (n / 2) then ⊤ else ⊥
  F_zero := fun n => by simp
  F_antitone := fun p n => by split_ifs <;> first | exact le_refl _ | exact bot_le | omega
  F_d := fun p n x hx => by
    by_cases hn : n % 2 = 1
    · rw [if_pos hn]; by_cases h1 : p ≤ 2 * (n / 2)
      · rw [if_pos (by omega)]; exact Submodule.mem_top
      · rw [if_neg h1, Submodule.mem_bot] at hx; simp [hx]
    · simp [hn]
  F_mul := fun p₁ p₂ {m n} x y hx hy => by
    by_cases h1 : p₁ ≤ 2 * (m / 2) <;> by_cases h2 : p₂ ≤ 2 * (n / 2)
    · rw [if_pos (by omega)]; exact Submodule.mem_top
    · rw [if_neg h2, Submodule.mem_bot] at hy; simp [hy]
    · rw [if_neg h1, Submodule.mem_bot] at hx; simp [hx]
    · rw [if_neg h1, Submodule.mem_bot] at hx; simp [hx]
  F_finite := fun n => by rw [if_neg (by omega)]
  leibniz := fun {m n} x y => by
    have hc : ∀ {a b : ℕ} (h : a = b) (z : ZMod 2), degCast (A := fun _ => ZMod 2) h z = z := by rintro _ _ rfl _; rfl
    rw [hc]; by_cases hm : m % 2 = 1 <;> by_cases hn : n % 2 = 1
    · have hmn : (m + n) % 2 = 0 := by omega
      simp [hm, hn, hmn, Nat.add_mod, polyOneVarAlg]; exact (CharTwo.add_self_eq_zero _).symm
    · have hmn : (m + n) % 2 = 1 := by omega
      simp [hm, hn, hmn, Nat.add_mod, polyOneVarAlg]
    · have hmn : (m + n) % 2 = 1 := by omega
      simp [hm, hn, hmn, Nat.add_mod, polyOneVarAlg]
    · have hmn : (m + n) % 2 = 0 := by omega
      simp [hm, hn, hmn, Nat.add_mod, polyOneVarAlg]

/-- `oneGenKoszulDGA` has `H^0 ≃ₗ 𝔽₂` and `H^{n+1} = 0`, giving a concrete acyclic witness. -/
theorem oneGenKoszulDGA_acyclic :
    Nonempty (oneGenKoszulDGA.Cohomology 0 ≃ₗ[ZMod 2] ZMod 2) ∧
      ∀ n, Subsingleton (oneGenKoszulDGA.Cohomology (n + 1)) := by
  refine ⟨⟨?_⟩, fun n => ⟨fun a b => Quotient.inductionOn' a fun u => Quotient.inductionOn' b fun v => ?_⟩⟩
  · have hbot : oneGenKoszulDGA.coboundaries 0 = ⊥ := rfl
    have htop : oneGenKoszulDGA.cocycles 0 = ⊤ := eq_top_iff.mpr fun _ _ => by
      show oneGenKoszulDGA.d 0 _ = 0; simp [oneGenKoszulDGA]; rfl
    exact ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot _ rfl)).trans
      ((LinearEquiv.ofEq _ _ htop).trans (Submodule.topEquiv (R := ZMod 2) (M := ZMod 2)))
  · change Submodule.Quotient.mk u = Submodule.Quotient.mk v; rw [Submodule.Quotient.eq]
    by_cases h : (n + 1) % 2 = 1
    · have hu : u.1 = 0 := by
        have h' : (if (n + 1) % 2 = 1 then LinearMap.id else (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2)) u.1 = 0 := u.2
        rw [if_pos h] at h'; exact h'
      have hv : v.1 = 0 := by
        have h' : (if (n + 1) % 2 = 1 then LinearMap.id else (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2)) v.1 = 0 := v.2
        rw [if_pos h] at h'; exact h'
      rw [show u - v = 0 from Subtype.ext (by simp [hu, hv])]; exact Submodule.zero_mem _
    · have hn : n % 2 = 1 := by omega
      exact ⟨u.1 - v.1, Subtype.ext (by
        change oneGenKoszulDGA.d n (u.1 - v.1) = u.1 - v.1; simp [oneGenKoszulDGA, hn]; rfl)⟩

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism.BorelSS
