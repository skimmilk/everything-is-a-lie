/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersMutualLocality4D

/-!
# 4D Borchers Equivalence Class Theorem & Shared CPT Operator

Packages the 4D Borchers Equivalence Class Theorem on top of `borchers_mutual_locality_same_parity`
and `borchers_shared_cpt_joint_system`:

1. **Parity-Unrestricted Cyclic Classification (`bosonic_cyclic_neg_one_eq_one`,
   `fermionic_eq_zero_of_neg_one_eq_one`, `one_dim_of_zero_cyclic`):**
   If a vacuum-cyclic field on `bg` is bosonic, then `bg.U (poincareRot (-1)) = 1` on `H`, forcing
   every fermionic field on `bg` to vanish identically; if a vanishing field is also vacuum-cyclic,
   then `H = ℂ Ω` is 1-dimensional so all operators commute.
2. **Borchers Equivalence Relation (`CyclicLocalFieldOn`, `BorchersClassRel`,
   `borchersClass4D_equivalence`):**
   On `CyclicLocalFieldOn bg` (local, vacuum-cyclic, holomorphic-spinor fields on `bg`), relative
   spacelike locality `BorchersClassRel bg` is an exact `Equivalence` relation (reflexive,
   symmetric, transitive) across arbitrary spin-statistics parities.
3. **Shared CPT Operator (`borchersClass4D_shared_cpt`):**
   Any two same-parity fields in the same Borchers equivalence class share the exact same unique
   antiunitary CPT operator `Θ`.

## Cyclicity Remark (`:φ²:`)
Relative locality is an equivalence relation only among fields that are both local and
vacuum-cyclic. For example, in the 4D free massive scalar theory the Wick square `:φ²:` is local
and relatively local to `φ`, yet acts only inside the even-particle-number subspace so the vacuum
`Ω` is not cyclic for `:φ²:`; hence `:φ²:` cannot serve as the middle field in transitivity.

## Scope
Asymptotic S-matrix equality `S(ψ) = S(φ)` for fields in the same Borchers equivalence class
requires Haag–Ruelle scattering theory, which remains open.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

section BorchersEquivalence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {bg : WightmanBackground4D H}

private lemma sl2c_neg_one_inv : (-1 : SL2C)⁻¹ = -1 := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma sl2Act_neg_one (x : Momentum) : sl2Act (-1 : SL2C) x = x := by
  unfold sl2Act
  have h1 : ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl
  rw [h1, Matrix.conjTranspose_neg, Matrix.conjTranspose_one, neg_mul, mul_neg, one_mul, mul_one, neg_neg]
  exact fromPauliMat_pauliMat x

private lemma poincareTestAct_rot_neg_one (f : TestFn4D) :
    poincareTestAct (poincareRot (-1 : SL2C)) f = f := by
  ext x; rw [poincareTestAct_apply]
  simp [poincareRot, sl2Act_neg_one]

private lemma spinorRep_toRealRep_neg_one {d : ℕ} (ρ : SpinorRep d) :
    ρ.toRealRep (-1 : SL2C)⁻¹ = ((-1 : ℂ) ^ ρ.parity) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [sl2c_neg_one_inv]; change ρ.holoRep (realSL2CEmbed (-1)) = _
  have hemb : realSL2CEmbed (-1 : SL2C) = (-1, -1) := by
    apply Prod.ext; · rfl
    · apply Subtype.ext
      change ((-1 : Matrix (Fin 2) (Fin 2) ℂ).adjugate)ᴴ = -1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  rw [hemb]; exact ρ.map_neg_one

private lemma bg_U_rot_neg_one_op {d : ℕ} {ρ : SpinorRep d} (ψ : FieldOnBackground4D bg ρ)
    (b : Bool) (α : Fin d) (f : TestFn4D) (u : bg.domain) :
    bg.U (poincareRot (-1 : SL2C)) (ψ.op b α f u : H) =
      ((-1 : ℂ) ^ ρ.parity) •
        (ψ.op b α f ⟨bg.U (poincareRot (-1 : SL2C)) (u : H), bg.domain_poincare_inv _ u.2⟩ : H) := by
  have hfield (α' : Fin d) (f' : TestFn4D) (v : bg.domain) :
      bg.U (poincareRot (-1 : SL2C)) (ψ.field α' f' v : H) =
        ((-1 : ℂ) ^ ρ.parity) •
          (ψ.field α' f' ⟨bg.U (poincareRot (-1 : SL2C)) (v : H), bg.domain_poincare_inv _ v.2⟩ : H) := by
    rw [ψ.poincare_covariant, poincareTestAct_rot_neg_one]
    simp only [poincareRot]
    rw [spinorRep_toRealRep_neg_one, Finset.sum_eq_single α']
    · simp
    · intro β _ hβα; simp [Matrix.one_apply_ne hβα.symm]
    · intro h; exact absurd (Finset.mem_univ α') h
  cases b
  · exact hfield α f u
  · refine sub_eq_zero.mp (eq_zero_of_orth_dense_span (by rw [Submodule.span_eq]; exact bg.domain_dense) ?_)
    intro w hw; let wdom : bg.domain := ⟨w, hw⟩
    rw [← inner_conj_symm, map_eq_zero, inner_sub_right, inner_smul_right, sub_eq_zero]
    have hU2 : bg.U (poincareRot (-1 : SL2C)) * bg.U (poincareRot (-1 : SL2C)) = 1 := by
      rw [← map_mul, show poincareRot (-1 : SL2C) * poincareRot (-1 : SL2C) = 1 from by
        change PoincareCover.mk ((-1 : SL2C) * (-1 : SL2C)) (0 + sl2Act (-1 : SL2C) 0) = PoincareCover.mk 1 0
        rw [sl2Act_neg_one, add_zero, neg_mul_neg, one_mul]]
      exact map_one _
    have hU_self (x y : H) : ⟪x, bg.U (poincareRot (-1 : SL2C)) y⟫_ℂ = ⟪bg.U (poincareRot (-1 : SL2C)) x, y⟫_ℂ := by
      have := (bg.U (poincareRot (-1 : SL2C))).inner_map_map x (bg.U (poincareRot (-1 : SL2C)) y)
      rw [show bg.U (poincareRot (-1 : SL2C)) (bg.U (poincareRot (-1 : SL2C)) y) = y from
        congr_arg (fun T : H →ₗᵢ[ℂ] H => T y) hU2] at this
      exact this.symm
    have hU_w := hfield α (conjTestFn f) wdom
    have hcc : conjTestFn (conjTestFn f) = f := by ext z; simp [conjTestFn_apply]
    have h1 := ψ.field_adj_inner α (conjTestFn f) wdom ⟨bg.U (poincareRot (-1 : SL2C)) (u : H), bg.domain_poincare_inv _ u.2⟩
    have h2 := ψ.field_adj_inner α (conjTestFn f) ⟨bg.U (poincareRot (-1 : SL2C)) (wdom : H), bg.domain_poincare_inv _ wdom.2⟩ u
    rw [hcc] at h1 h2
    have hpar_star : starRingEnd ℂ ((-1 : ℂ) ^ ρ.parity) = (-1 : ℂ) ^ ρ.parity := by
      by_cases h : Even ρ.parity <;> [rw [h.neg_one_pow, map_one]; rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, map_neg, map_one]]
    have hpar_sq : ((-1 : ℂ) ^ ρ.parity) * ((-1 : ℂ) ^ ρ.parity) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hU_w' : (ψ.field α (conjTestFn f) ⟨bg.U (poincareRot (-1 : SL2C)) (wdom : H), bg.domain_poincare_inv _ wdom.2⟩ : H) =
        ((-1 : ℂ) ^ ρ.parity) • bg.U (poincareRot (-1 : SL2C)) (ψ.field α (conjTestFn f) wdom : H) := by
      have h := congr_arg (((-1 : ℂ) ^ ρ.parity) • ·) hU_w
      rw [smul_smul, hpar_sq, one_smul] at h; exact h.symm
    change ⟪(wdom : H), bg.U (poincareRot (-1 : SL2C)) (ψ.fieldAdj α f u : H)⟫_ℂ =
      ((-1 : ℂ) ^ ρ.parity) * ⟪(wdom : H), (ψ.fieldAdj α f _ : H)⟫_ℂ
    rw [hU_self, ← h2, hU_w', inner_smul_left, hpar_star, ← hU_self, h1]

private lemma bosonic_cyclic_neg_one_eq_one {d : ℕ} {ρ : SpinorRep d}
    (φ : FieldOnBackground4D bg ρ)
    (hcyc : Dense (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (heven : Even ρ.parity) (v : H) :
    bg.U (poincareRot (-1 : SL2C)) v = v := by
  have hword : ∀ w : BorchersWord d,
      bg.U (poincareRot (-1 : SL2C)) (evalPureStarWord φ.toPureWightmanField4D w : H) =
        (evalPureStarWord φ.toPureWightmanField4D w : H) := by
    intro w; induction w with
    | nil => exact bg.Ω_inv _
    | cons p w' ih =>
      rcases p with ⟨b, α, f⟩
      have h1 : (evalPureStarWord φ.toPureWightmanField4D ((b, α, f) :: w') : H) =
          (φ.op b α f (evalPureStarWord φ.toPureWightmanField4D w') : H) := by
        simp only [evalPureStarWord]; cases b <;> rfl
      rw [h1]
      exact (bg_U_rot_neg_one_op φ b α f (evalPureStarWord φ.toPureWightmanField4D w')).trans (by
        rw [heven.neg_one_pow, one_smul]
        have hdom : (⟨bg.U (poincareRot (-1 : SL2C)) (evalPureStarWord φ.toPureWightmanField4D w' : H),
            bg.domain_poincare_inv _ (evalPureStarWord φ.toPureWightmanField4D w').2⟩ : bg.domain) =
            evalPureStarWord φ.toPureWightmanField4D w' := Subtype.ext ih
        rw [hdom])
  have hspan : ∀ x ∈ (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H),
      bg.U (poincareRot (-1 : SL2C)) x = x := fun x hx =>
    Submodule.span_induction (by rintro _ ⟨w, _, rfl⟩; exact hword w) (map_zero _)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb]) (fun c a _ ha => by rw [map_smul, ha]) hx
  exact (isClosed_eq (bg.U (poincareRot (-1 : SL2C))).continuous continuous_id).closure_subset
    (closure_mono hspan (hcyc.closure_eq.symm ▸ Set.mem_univ v))

private lemma fermionic_eq_zero_of_neg_one_eq_one {d : ℕ} {ρ : SpinorRep d}
    (ψ : FieldOnBackground4D bg ρ) (hneg : ∀ v : H, bg.U (poincareRot (-1 : SL2C)) v = v)
    (hodd : Odd ρ.parity) (b : Bool) (α : Fin d) (f : TestFn4D) (u : bg.domain) :
    ψ.op b α f u = 0 := by
  apply Subtype.ext
  have h1 := bg_U_rot_neg_one_op ψ b α f u
  rw [hneg _, hodd.neg_one_pow, neg_one_smul] at h1
  have hdom : (⟨bg.U (poincareRot (-1 : SL2C)) (u : H), bg.domain_poincare_inv _ u.2⟩ : bg.domain) = u :=
    Subtype.ext (hneg _)
  rw [hdom] at h1
  have h2 : (2 : ℂ) • (ψ.op b α f u : H) = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma one_dim_of_zero_cyclic {d : ℕ} {ρ : SpinorRep d}
    (φ : FieldOnBackground4D bg ρ)
    (hcyc : Dense (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (hzero : ∀ b α f u, φ.op b α f u = 0) (v : H) :
    v = ⟪bg.Ω, v⟫_ℂ • bg.Ω := by
  refine sub_eq_zero.mp (eq_zero_of_orth_dense_span hcyc ?_)
  rintro _ ⟨w, _, rfl⟩
  cases w with
  | nil =>
    change ⟪v - ⟪bg.Ω, v⟫_ℂ • bg.Ω, bg.Ω⟫_ℂ = 0
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, bg.Ω_norm, inner_conj_symm]
    simp
  | cons p w' =>
    rcases p with ⟨b, α, f⟩
    have h1 : (evalPureStarWord φ.toPureWightmanField4D ((b, α, f) :: w') : H) =
        (φ.op b α f (evalPureStarWord φ.toPureWightmanField4D w') : H) := by
      simp only [evalPureStarWord]; cases b <;> rfl
    rw [h1, hzero b α f (evalPureStarWord φ.toPureWightmanField4D w')]; simp

/-- Bundled local, vacuum-cyclic, holomorphic-spinor field on a fixed `WightmanBackground4D H`. -/
structure CyclicLocalFieldOn (bg : WightmanBackground4D H) where
  d : ℕ
  ρ : SpinorRep d
  hρ : IsHolomorphicSpinorRep ρ
  field : FieldOnBackground4D bg ρ
  cyclic : Dense (Submodule.span ℂ (localPureStarFieldMonomials field.toPureWightmanField4D Set.univ) : Set H)
  self_local : RelativelyLocal4D field field

/-- **Borchers Equivalence Relation (`BorchersClassRel`):**
Two cyclic local fields on `bg` lie in the same Borchers equivalence class iff they are
relatively spacelike local (`RelativelyLocal4D`).

*Cyclicity note:* Relative locality is an equivalence relation only on fields that are both local
and vacuum-cyclic. For instance, `:φ²:` in the 4D free massive scalar theory is local and
relatively local to `φ`, yet fails vacuum cyclicity and cannot serve as the middle field in
transitivity. -/
def BorchersClassRel (bg : WightmanBackground4D H) (F G : CyclicLocalFieldOn bg) : Prop :=
  RelativelyLocal4D F.field G.field

/-- **4D Borchers Equivalence Class Theorem (`borchersClass4D_equivalence`):**
Relative spacelike locality `BorchersClassRel bg` is an exact `Equivalence` relation (reflexive,
symmetric, and transitive) on `CyclicLocalFieldOn bg` across arbitrary spin-statistics parities. -/
theorem borchersClass4D_equivalence (bg : WightmanBackground4D H) :
    Equivalence (BorchersClassRel bg) where
  refl F := F.self_local
  symm h := relativelyLocal4D_symm h
  trans {F G K} hFG hGK := by
    by_cases h1 : Even G.ρ.parity ↔ Even F.ρ.parity
    · by_cases h2 : Even G.ρ.parity ↔ Even K.ρ.parity
      · exact borchers_mutual_locality_same_parity G.field G.hρ G.cyclic G.self_local
          F.field F.hρ h1 (relativelyLocal4D_symm hFG) K.field K.hρ h2 hGK
      · by_cases hGe : Even G.ρ.parity
        · have hKo : Odd K.ρ.parity := Nat.not_even_iff_odd.mp fun hKe => h2 ⟨fun _ => hKe, fun _ => hGe⟩
          have hK0 := fermionic_eq_zero_of_neg_one_eq_one K.field
            (bosonic_cyclic_neg_one_eq_one G.field G.cyclic hGe) hKo
          intro b₁ b₂ α β f g _ u; rw [hK0, hK0, map_zero, smul_zero]
        · have hKe : Even K.ρ.parity := by by_contra h; exact h2 ⟨fun h' => absurd h' hGe, fun h' => absurd h' h⟩
          have hFo : Odd F.ρ.parity := Nat.not_even_iff_odd.mp fun hFe => hGe (h1.mpr hFe)
          have hF0 := fermionic_eq_zero_of_neg_one_eq_one F.field
            (bosonic_cyclic_neg_one_eq_one K.field K.cyclic hKe) hFo
          intro b₁ b₂ α β f g _ u; rw [hF0, hF0, map_zero, smul_zero]
    · by_cases hGe : Even G.ρ.parity
      · have hFo : Odd F.ρ.parity := Nat.not_even_iff_odd.mp fun hFe => h1 ⟨fun _ => hFe, fun _ => hGe⟩
        have hF0 := fermionic_eq_zero_of_neg_one_eq_one F.field
          (bosonic_cyclic_neg_one_eq_one G.field G.cyclic hGe) hFo
        intro b₁ b₂ α β f g _ u; rw [hF0, hF0, map_zero, smul_zero]
      · have hFe : Even F.ρ.parity := by by_contra h; exact h1 ⟨fun h' => absurd h' hGe, fun h' => absurd h' h⟩
        have hneg := bosonic_cyclic_neg_one_eq_one F.field F.cyclic hFe
        by_cases hKe : Even K.ρ.parity
        · have hGo : Odd G.ρ.parity := Nat.not_even_iff_odd.mp hGe
          have h1d := one_dim_of_zero_cyclic G.field G.cyclic
            (fermionic_eq_zero_of_neg_one_eq_one G.field hneg hGo)
          intro b₁ b₂ α β f g _ u
          have hpar_ev : ((-1 : ℂ) ^ (F.ρ.parity * K.ρ.parity)) = 1 := (hFe.mul_right _).neg_one_pow
          rw [hpar_ev, one_smul]; apply Subtype.ext
          let cu : ℂ := ⟪bg.Ω, (u : H)⟫_ℂ
          let cF : ℂ := ⟪bg.Ω, (F.field.op b₁ α f ⟨bg.Ω, bg.Ω_mem_domain⟩ : H)⟫_ℂ
          let cK : ℂ := ⟪bg.Ω, (K.field.op b₂ β g ⟨bg.Ω, bg.Ω_mem_domain⟩ : H)⟫_ℂ
          have hu_eq : u = cu • (⟨bg.Ω, bg.Ω_mem_domain⟩ : bg.domain) := Subtype.ext (h1d u)
          have hF_om : F.field.op b₁ α f ⟨bg.Ω, bg.Ω_mem_domain⟩ = cF • ⟨bg.Ω, bg.Ω_mem_domain⟩ :=
            Subtype.ext (h1d _)
          have hK_om : K.field.op b₂ β g ⟨bg.Ω, bg.Ω_mem_domain⟩ = cK • ⟨bg.Ω, bg.Ω_mem_domain⟩ :=
            Subtype.ext (h1d _)
          rw [hu_eq, map_smul, map_smul, map_smul, map_smul, hK_om, hF_om, map_smul, map_smul,
            hF_om, hK_om, smul_smul, smul_smul, smul_smul, smul_smul,
            show cu * cK * cF = cu * cF * cK by ring]
        · have hK0 := fermionic_eq_zero_of_neg_one_eq_one K.field hneg (Nat.not_even_iff_odd.mp hKe)
          intro b₁ b₂ α β f g _ u; rw [hK0, hK0, map_zero, smul_zero]

/-- **Shared CPT Operator across a Borchers Equivalence Class (`borchersClass4D_shared_cpt`):**
If `F` and `G` are in the same Borchers equivalence class (`BorchersClassRel bg F G`) with the
same parity (`Even F.ρ.parity ↔ Even G.ρ.parity`), then the unique antiunitary CPT operator `Θ` of
`F` equals the unique antiunitary CPT operator of `G` and satisfies `IsCPTOperatorOn4D` on `G`. -/
theorem borchersClass4D_shared_cpt (bg : WightmanBackground4D H)
    (F G : CyclicLocalFieldOn bg) (hrel : BorchersClassRel bg F G)
    (hpar : Even F.ρ.parity ↔ Even G.ρ.parity) :
    let FF := F.field.toStandardWightmanField4D F.cyclic
    let FG := G.field.toStandardWightmanField4D G.cyclic
    let hwlcF : WeakLocalCommutativity4D FF := weakLocalCommutativity_of_strictLocality FF F.hρ
      ((relativelyLocal4D_self_iff_strictLocal F.field F.cyclic).mp F.self_local)
    let hwlcG : WeakLocalCommutativity4D FG := weakLocalCommutativity_of_strictLocality FG G.hρ
      ((relativelyLocal4D_self_iff_strictLocal G.field G.cyclic).mp G.self_local)
    let ΘF := cptOpOfWLC FF F.hρ hwlcF
    let ΘG := cptOpOfWLC FG G.hρ hwlcG
    IsCPTOperatorOn4D FG ΘF ∧ ∀ v : H, ΘF v = ΘG v := by
  intro FF FG hwlcF hwlcG ΘF ΘG
  have hjoint := (borchers_shared_cpt_joint_system F.field F.hρ F.cyclic F.self_local
    G.field G.hρ hpar hrel).1
  let Φ := directSumStandardField F.field F.cyclic G.field hpar
  have heval_inr (w : BorchersWord G.d) :
      evalPureStarWord Φ.toPureWightmanField4D
        (w.map fun p => (p.1, finSumFinEquiv (Sum.inr p.2.1), p.2.2)) =
        evalPureStarWord G.field.toPureWightmanField4D w := by
    induction w with
    | nil => rfl
    | cons p w' ih =>
      rcases p with ⟨b, α, f⟩
      simp only [List.map_cons, evalPureStarWord, ih]
      cases b <;>
        (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, Φ, directSumStandardField,
          FieldOnBackground4D.toStandardWightmanField4D, FieldOnBackground4D.toPureWightmanField4D,
          directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
  have hG_op : IsCPTOperatorOn4D FG ΘF := by
    refine ⟨hjoint.1, hjoint.2.1, fun b α f w => ?_⟩
    let wΦ : BorchersWord (F.d + G.d) := w.map fun p => (p.1, finSumFinEquiv (Sum.inr p.2.1), p.2.2)
    obtain ⟨hmem_raw, heq⟩ := hjoint.2.2 b (finSumFinEquiv (Sum.inr α)) f wΦ
    have hmem : ΘF (evalPureStarWord Φ.toPureWightmanField4D wΦ : H) ∈ bg.domain := hmem_raw
    have hmem' : ΘF (evalPureStarWord FG.toPureWightmanField4D w : H) ∈ FG.domain := by
      have h1 : evalPureStarWord Φ.toPureWightmanField4D wΦ = evalPureStarWord FG.toPureWightmanField4D w :=
        heval_inr w
      rwa [← h1]
    refine ⟨hmem', ?_⟩
    have hdom : (⟨ΘF (evalPureStarWord Φ.toPureWightmanField4D wΦ : H), hmem⟩ : bg.domain) =
        ⟨ΘF (evalPureStarWord FG.toPureWightmanField4D w : H), hmem'⟩ :=
      Subtype.ext (congr_arg ΘF (congr_arg Subtype.val (heval_inr w)))
    have hev_eq : (evalPureStarWord Φ.toPureWightmanField4D wΦ : bg.domain) =
        evalPureStarWord FG.toPureWightmanField4D w := heval_inr w
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at heq
    simp only [cptSpinorMatrix_directSum_inr, Equiv.symm_apply_apply, zero_smul,
      Finset.sum_const_zero, zero_add] at heq
    have hdom' : ∀ (b' : Bool) (β : Fin G.d) (g : TestFn4D),
        (pureFieldOrAdj Φ.toPureWightmanField4D b' (finSumFinEquiv (Sum.inr β)) g
          ⟨ΘF (evalPureStarWord Φ.toPureWightmanField4D wΦ : H), hmem⟩ : H) =
        (pureFieldOrAdj FG.toPureWightmanField4D b' β g
          ⟨ΘF (evalPureStarWord FG.toPureWightmanField4D w : H), hmem'⟩ : H) := by
      intro b' β g
      cases b' <;>
        (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, Φ, FG, directSumStandardField,
          FieldOnBackground4D.toStandardWightmanField4D, FieldOnBackground4D.toPureWightmanField4D,
          directSumFieldOnBg, Equiv.symm_apply_apply]; exact congr_arg Subtype.val (congr_arg _ hdom))
    have hlhs : (pureFieldOrAdj Φ.toPureWightmanField4D b (finSumFinEquiv (Sum.inr α)) f
          (evalPureStarWord Φ.toPureWightmanField4D wΦ) : H) =
        (pureFieldOrAdj FG.toPureWightmanField4D b α f (evalPureStarWord FG.toPureWightmanField4D w) : H) := by
      cases b <;>
        (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, Φ, FG, directSumStandardField,
          FieldOnBackground4D.toStandardWightmanField4D, FieldOnBackground4D.toPureWightmanField4D,
          directSumFieldOnBg, Equiv.symm_apply_apply]; exact congr_arg Subtype.val (congr_arg _ hev_eq))
    calc ΘF (pureFieldOrAdj FG.toPureWightmanField4D b α f (evalPureStarWord FG.toPureWightmanField4D w) : H)
        = ΘF (pureFieldOrAdj Φ.toPureWightmanField4D b (finSumFinEquiv (Sum.inr α)) f
            (evalPureStarWord Φ.toPureWightmanField4D wΦ) : H) := congr_arg ΘF hlhs.symm
      _ = ∑ β : Fin G.d, cptSpinorMatrix G.ρ b α β •
            (pureFieldOrAdj Φ.toPureWightmanField4D (!b) (finSumFinEquiv (Sum.inr β)) (cptTestFn f)
              ⟨ΘF (evalPureStarWord Φ.toPureWightmanField4D wΦ : H), hmem⟩ : H) := heq
      _ = ∑ β : Fin G.d, cptSpinorMatrix G.ρ b α β •
            (pureFieldOrAdj FG.toPureWightmanField4D (!b) β (cptTestFn f)
              ⟨ΘF (evalPureStarWord FG.toPureWightmanField4D w : H), hmem'⟩ : H) :=
          Finset.sum_congr rfl fun β _ => congr_arg (cptSpinorMatrix G.ρ b α β • ·) (hdom' (!b) β (cptTestFn f))
  have hΘG_op : IsCPTOperatorOn4D FG ΘG := by
    have h := wlc_implies_cpt_4d FG G.hρ hwlcG
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  exact ⟨hG_op, cptOp_unique_4d (isCPTIsometryOn4D_of_isCPTOperatorOn4D hG_op)
    (isCPTIsometryOn4D_of_isCPTOperatorOn4D hΘG_op)⟩

end BorchersEquivalence
end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
