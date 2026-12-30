/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction.ReconstructedSpectral
import SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics.StandardSpinStatisticsMaster
import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.GeneralDynamicalCPTMaster

/-!
# Unconditional 4D General-Spinor Wightman Reconstruction Theorem (Streater–Wightman Theorem 3-7)

Closes the full loop between purely distributional 4D Wightman axioms (`WightmanDistSystem ρ`)
and operator-level 4D Wightman quantum field theory (`StandardWightmanField4D ρ H`):

1. **Reconstruction (`reconstructStandardWightmanField`):**
   Assembles `StandardWightmanField4D ρ (ReconstructedHilbert S)` from any `S : WightmanDistSystem ρ`
   (arbitrary finite-dimensional spinor representation `ρ : SpinorRep d`), discharging all axioms
   including SNAG forward-cone spectral support, weak domain temperedness, and vacuum cyclicity.
2. **Exact Reproduction & Locality Transfer (`wightmanDist_reconstructStandardWightmanField`,
   `reconstructStandardWightmanField_comm`, `reconstructStandardWightmanField_anticomm`):**
   Proves `wightmanDist (reconstructStandardWightmanField S) b α = S.W b α` for every `n, b, α`,
   and lifts distributional spacelike commutativity / anticommutativity to operator-level all-pair
   locality on `F.domain`.
3. **Uniqueness up to Unique Unitary Equivalence (`reconstructStandardWightmanField_unique_unitary`):**
   Every `F : StandardWightmanField4D ρ H` sharing the distributions `S.W` admits a unique unitary
   equivalence `V : ReconstructedHilbert S ≃ₗᵢ[ℂ] H` mapping vacuum to vacuum and intertwining
   Poincaré unitaries and all smeared field/adjoint operators on the Borchers domain.
4. **Automatic Corollaries:**
   Reconstructed theories automatically inherit Reeh–Schlieder cyclicity/separability, 4D
   Spin–Statistics, and general-spinor operator-level Dynamical CPT.
5. **Non-Vacuous Round-Trip Witnesses (`freeScalar_wightman_reconstruction_roundtrip`,
   `freeDirac_wightman_reconstruction_roundtrip`):**
   Extracts `WightmanDistSystem` from both 4D free massive Klein–Gordon and 4D free massive Dirac
   (`m > 0`), reconstructs them via `reconstructStandardWightmanField`, and exhibits the unique
   unitary equivalence back to `BosonicFockHilbert m` and `FermionicFockHilbert m`.

Note on scope: the spacelike cluster property is omitted from `WightmanDistSystem`, and
accordingly `reconstructStandardWightmanField` constructs a Poincaré-invariant cyclic vacuum `Ω`
without claiming uniqueness of the translation-invariant vacuum ray (matching
`StandardWightmanField4D`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Assembly of `StandardWightmanField4D` & Exact Distribution Reproduction -/

section Reconstruction

variable {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ)

/-- The reconstructed `PureWightmanField4D` associated to `S : WightmanDistSystem ρ`. -/
def reconstructPureWightmanField : PureWightmanField4D ρ (ReconstructedHilbert S) where
  U := reconstructedU S
  U_trans_cont := reconstructedU_trans_cont S
  spectral_condition := reconstructed_spectral_condition S
  Ω := reconstructedΩ S
  Ω_norm := reconstructedΩ_norm S
  Ω_inv := reconstructedU_Ω S
  domain := reconstructedDomain S
  domain_dense := reconstructedDomain_dense S
  Ω_mem_domain := reconstructedΩ_mem_domain S
  domain_poincare_inv := reconstructedDomain_poincare_inv S
  field := reconstructedField S
  fieldAdj := reconstructedFieldAdj S
  field_adj_inner := reconstructedField_adj_inner S
  poincare_covariant := reconstructedField_poincare_covariant S
  field_vac_continuous := reconstructedFieldOrAdj_vac_continuous S false
  fieldAdj_vac_continuous := reconstructedFieldOrAdj_vac_continuous S true

lemma evalPureStarWord_reconstruct (w : ReconWord d) :
    (evalPureStarWord (reconstructPureWightmanField S) w : ReconstructedHilbert S) =
      gnsWordVec S w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨b, α, f⟩
    have hdom : evalPureStarWord (reconstructPureWightmanField S) w =
        ⟨gnsWordVec S w, gnsEmbed_mem_domain S (wordSingle w)⟩ := Subtype.ext ih
    simp only [evalPureStarWord, hdom]
    cases b
    · exact reconstructedFieldOrAdj_wordVec S false α f w
    · exact reconstructedFieldOrAdj_wordVec S true α f w

/-- **Streater–Wightman Theorem 3-7 (Existence):**
Every general-spinor 4D Wightman distribution system `S : WightmanDistSystem ρ` reconstructs
a full `StandardWightmanField4D ρ (ReconstructedHilbert S)`. -/
def reconstructStandardWightmanField : StandardWightmanField4D ρ (ReconstructedHilbert S) where
  toPureWightmanField4D := reconstructPureWightmanField S
  field_weak_continuous := reconstructedField_weak_continuous S
  vacuum_cyclic := by
    have hsub : (reconstructedDomain S : Set (ReconstructedHilbert S)) ⊆
        (Submodule.span ℂ (localPureStarFieldMonomials (reconstructPureWightmanField S) Set.univ) :
          Set (ReconstructedHilbert S)) := by
      rintro _ ⟨x, rfl⟩
      have hx : x = ∑ w ∈ x.support, x w • wordSingle w := by
        conv_lhs => rw [← Finsupp.sum_single x]
        simp [Finsupp.sum, wordSingle, Finsupp.smul_single]
      rw [hx, map_sum]
      refine Submodule.sum_mem _ fun w _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ (x w) (Submodule.subset_span ?_)
      exact ⟨w, fun _ _ => Set.subset_univ _, (evalPureStarWord_reconstruct S w).symm⟩
    exact (reconstructedDomain_dense S).mono hsub

/-- **Exact `n`-Point Reproduction:**
The `n`-point Wightman distributions of `reconstructStandardWightmanField S` coincide identically
with `S.W` for all `n : ℕ`, `b : Fin n → Bool`, and `α : Fin n → Fin d`. -/
theorem wightmanDist_reconstructStandardWightmanField {n : ℕ}
    (b : Fin n → Bool) (α : Fin n → Fin d) :
    wightmanDist (reconstructStandardWightmanField S) b α = S.W b α := by
  symm
  refine wightmanDist_unique (reconstructStandardWightmanField S) b α fun f => ?_
  change S.W b α (prodSchwartz f) =
    ⟪reconstructedΩ S,
      (evalPureStarWord (reconstructPureWightmanField S) (List.ofFn fun k => (b k, α k, f k)) :
        ReconstructedHilbert S)⟫_ℂ
  rw [evalPureStarWord_reconstruct, reconstructedΩ, gnsWordVec_inner, wordAdj_nil, List.nil_append,
    evalWordDist_ofFn]

/-! ### Section 2: Distributional-to-Operator Locality Transfer -/

private lemma reconstruct_locality_sign (ε : ℂ)
    (hswap : ∀ (u v : ReconWord d) (b₁ b₂ : Bool) (α₁ α₂ : Fin d) (f₁ f₂ : TestFn4D),
      SpacelikeSeparated f₁ f₂ →
      evalWordDist S.W (u ++ (b₂, α₂, f₂) :: (b₁, α₁, f₁) :: v) =
        ε * evalWordDist S.W (u ++ (b₁, α₁, f₁) :: (b₂, α₂, f₂) :: v))
    (b₁ b₂ : Bool) (α₁ α₂ : Fin d) (f₁ f₂ : TestFn4D) (hsep : SpacelikeSeparated f₁ f₂)
    (ψ : (reconstructPureWightmanField S).domain) :
    pureFieldOrAdj (reconstructPureWightmanField S) b₂ α₂ f₂
        (pureFieldOrAdj (reconstructPureWightmanField S) b₁ α₁ f₁ ψ) =
      ε • pureFieldOrAdj (reconstructPureWightmanField S) b₁ α₁ f₁
        (pureFieldOrAdj (reconstructPureWightmanField S) b₂ α₂ f₂ ψ) := by
  rcases ψ with ⟨_, ⟨x, rfl⟩⟩
  apply Subtype.ext
  have hact (b : Bool) (α : Fin d) (f : TestFn4D) (y : BorchersAlg d) :
      (pureFieldOrAdj (reconstructPureWightmanField S) b α f
        ⟨gnsEmbed S y, gnsEmbed_mem_domain S y⟩ : ReconstructedHilbert S) =
        gnsEmbed S (leftMulAlg b α f y) := by
    cases b
    · exact reconstructedFieldOrAdj_embed S false α f y
    · exact reconstructedFieldOrAdj_embed S true α f y
  have h1 : pureFieldOrAdj (reconstructPureWightmanField S) b₁ α₁ f₁
      ⟨gnsEmbed S x, gnsEmbed_mem_domain S x⟩ =
      ⟨gnsEmbed S (leftMulAlg b₁ α₁ f₁ x), gnsEmbed_mem_domain S _⟩ := Subtype.ext (hact b₁ α₁ f₁ x)
  have h2 : pureFieldOrAdj (reconstructPureWightmanField S) b₂ α₂ f₂
      ⟨gnsEmbed S x, gnsEmbed_mem_domain S x⟩ =
      ⟨gnsEmbed S (leftMulAlg b₂ α₂ f₂ x), gnsEmbed_mem_domain S _⟩ := Subtype.ext (hact b₂ α₂ f₂ x)
  rw [h1, h2, Submodule.coe_smul_of_tower, hact b₂ α₂ f₂, hact b₁ α₁ f₁, ← map_smul, ← sub_eq_zero,
    ← map_sub]
  clear h1 h2
  have hnull : leftMulAlg b₂ α₂ f₂ (leftMulAlg b₁ α₁ f₁ x) -
      ε • leftMulAlg b₁ α₁ f₁ (leftMulAlg b₂ α₂ f₂ x) ∈ gnsNullSpace S := fun y => by
    rw [borchersInner_sub_right, borchersInner_smul_right, sub_eq_zero]
    induction y using Finsupp.induction_linear with
    | zero => simp [borchersInner_zero_left]
    | add y₁ y₂ ih₁ ih₂ => simp only [borchersInner_add_left, ih₁, ih₂, mul_add]
    | single u cu =>
      induction x using Finsupp.induction_linear with
      | zero => simp [borchersInner_zero_right]
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, borchersInner_add_right, ih₁, ih₂, mul_add]
      | single v cv =>
        simp only [leftMulAlg_single, borchersInner_single_single]
        rw [hswap (wordAdj u) v b₁ b₂ α₁ α₂ f₁ f₂ hsep]; ring
  change gnsToHilbert S (gnsQuotMk S _) = 0
  rw [(gnsQuotMk_eq_zero_iff S _).mpr hnull, map_zero]

/-- Distributional spacelike commutativity transfers to all-pair operator spacelike commutativity. -/
theorem reconstructStandardWightmanField_comm (hcomm : DistSpacelikeComm S) :
    PureStarOpSpacelikeComm (reconstructStandardWightmanField S).toPureWightmanField4D :=
  fun b₁ b₂ α₁ α₂ f₁ f₂ hsep ψ => by
    have h := reconstruct_locality_sign S 1 (fun u v c₁ c₂ γ₁ γ₂ g₁ g₂ hs => by
      rw [one_mul]; exact hcomm.evalWord_swap u v hs) b₁ b₂ α₁ α₂ f₁ f₂ hsep ψ
    rw [one_smul] at h
    exact sub_eq_zero.mpr h.symm

/-- Distributional spacelike anticommutativity transfers to all-pair operator spacelike anticommutativity. -/
theorem reconstructStandardWightmanField_anticomm (hanti : DistSpacelikeAnticomm S) :
    PureStarOpSpacelikeAnticomm (reconstructStandardWightmanField S).toPureWightmanField4D :=
  fun b₁ b₂ α₁ α₂ f₁ f₂ hsep ψ => by
    have h := reconstruct_locality_sign S (-1) (fun u v c₁ c₂ γ₁ γ₂ g₁ g₂ hs => by
      rw [neg_one_mul]; exact hanti.evalWord_swap u v hs) b₁ b₂ α₁ α₂ f₁ f₂ hsep ψ
    rw [neg_one_smul] at h
    change pureFieldOrAdj (reconstructPureWightmanField S) b₁ α₁ f₁
        (pureFieldOrAdj (reconstructPureWightmanField S) b₂ α₂ f₂ ψ) +
      pureFieldOrAdj (reconstructPureWightmanField S) b₂ α₂ f₂
        (pureFieldOrAdj (reconstructPureWightmanField S) b₁ α₁ f₁ ψ) = 0
    rw [h, add_neg_cancel]

/-! ### Section 3: Uniqueness up to Unique Unitary Equivalence -/

/-- **Streater–Wightman Theorem 3-7 (Uniqueness up to Unique Unitary Equivalence):**
Any `F : StandardWightmanField4D ρ H` whose `n`-point Wightman distributions equal `S.W` admits a
unique unitary equivalence `V : ReconstructedHilbert S ≃ₗᵢ[ℂ] H` mapping vacuum to vacuum and
intertwining the Borchers field algebra and unitary Poincaré representation. -/
theorem reconstructStandardWightmanField_unique_unitary {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hW : ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d), wightmanDist F b α = S.W b α) :
    ∃! V : ReconstructedHilbert S ≃ₗᵢ[ℂ] H,
      V (reconstructStandardWightmanField S).Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert S),
        V ((reconstructStandardWightmanField S).U g ψ) = F.U g (V ψ)) ∧
      (∀ w : ReconWord d,
        V (evalPureStarWord (reconstructStandardWightmanField S).toPureWightmanField4D w :
            ReconstructedHilbert S) = (evalPureStarWord F.toPureWightmanField4D w : H)) ∧
      (∀ (b : Bool) (α : Fin d) (f : TestFn4D) (ψ : (reconstructStandardWightmanField S).domain),
        ∃ hmem : V (ψ : ReconstructedHilbert S) ∈ F.domain,
          V (pureFieldOrAdj (reconstructStandardWightmanField S).toPureWightmanField4D b α f ψ :
              ReconstructedHilbert S) =
            (pureFieldOrAdj F.toPureWightmanField4D b α f ⟨V (ψ : ReconstructedHilbert S), hmem⟩ : H)) := by
  let evalAlg : BorchersAlg d →ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ fun w : ReconWord d => (evalPureStarWord F.toPureWightmanField4D w : H)
  let evalAlgDom : BorchersAlg d →ₗ[ℂ] F.domain :=
    Finsupp.linearCombination ℂ fun w : ReconWord d => evalPureStarWord F.toPureWightmanField4D w
  have hevalAlg_coe (x : BorchersAlg d) : evalAlg x = (evalAlgDom x : H) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single w c => simp [evalAlg, evalAlgDom]
  have hevalAlg_word (w : ReconWord d) :
      evalAlg (wordSingle w) = (evalPureStarWord F.toPureWightmanField4D w : H) := by
    simp [evalAlg, wordSingle]
  have hevalAlg_inner (x y : BorchersAlg d) : ⟪evalAlg x, evalAlg y⟫_ℂ = borchersInner S x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp [borchersInner_zero_left]
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, inner_add_left, borchersInner_add_left, ih₁, ih₂]
    | single w₁ c₁ =>
      induction y using Finsupp.induction_linear with
      | zero => simp [borchersInner_zero_right]
      | add y₁ y₂ ih₁ ih₂ => simp only [map_add, inner_add_right, borchersInner_add_right, ih₁, ih₂]
      | single w₂ c₂ =>
        simp only [evalAlg, Finsupp.linearCombination_single, inner_smul_left, inner_smul_right,
          borchersInner_single_single, inner_evalPureStarWord_wordAdj, ← evalWordDist_wightmanDist]
        have hdist : evalWordDist (wightmanDist F) (wordAdj w₁ ++ w₂) = evalWordDist S.W (wordAdj w₁ ++ w₂) := by
          unfold evalWordDist
          exact congrArg
            (fun T : SchwartzConfig (wordAdj w₁ ++ w₂).length →L[ℂ] ℂ =>
              T (prodSchwartz fun k => (wordAdj w₁ ++ w₂)[k.1].2.2))
            (hW (fun k => (wordAdj w₁ ++ w₂)[k.1].1) (fun k => (wordAdj w₁ ++ w₂)[k.1].2.1))
        rw [hdist, Complex.star_def]; ring
  have hker : gnsNullSpace S ≤ LinearMap.ker evalAlg := fun x hx => by
    rw [LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := ℂ), hevalAlg_inner, (mem_gnsNullSpace_iff S x).mp hx]
  let V₀LM : GNSQuot S →ₗ[ℂ] H := Submodule.liftQ (gnsNullSpace S) evalAlg hker
  let V₀ : GNSQuot S →ₗᵢ[ℂ] H :=
    { toLinearMap := V₀LM
      norm_map' := fun q => by
        obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S q
        have hsq : ‖V₀LM (gnsQuotMk S x)‖ ^ 2 = ‖gnsQuotMk S x‖ ^ 2 := by
          have h1 : ⟪V₀LM (gnsQuotMk S x), V₀LM (gnsQuotMk S x)⟫_ℂ = ⟪gnsQuotMk S x, gnsQuotMk S x⟫_ℂ :=
            hevalAlg_inner x x
          have hre := congrArg (RCLike.re (K := ℂ)) h1
          simpa only [inner_self_eq_norm_sq] using hre
        nlinarith [norm_nonneg (gnsQuotMk S x), norm_nonneg (V₀LM (gnsQuotMk S x))] }
  let fV : ReconstructedHilbert S → H := UniformSpace.Completion.extension V₀
  have hfV_cont : Continuous fV := UniformSpace.Completion.continuous_extension
  have hfV_coe (q : GNSQuot S) : fV (q : ReconstructedHilbert S) = V₀ q :=
    UniformSpace.Completion.extension_coe V₀.isometry.uniformContinuous q
  let V_li : ReconstructedHilbert S →ₗᵢ[ℂ] H :=
    { toFun := fV
      map_add' := fun u v => UniformSpace.Completion.induction_on₂ u v
        (isClosed_eq (hfV_cont.comp continuous_add) ((hfV_cont.comp continuous_fst).add (hfV_cont.comp continuous_snd)))
        fun a b => by
          change fV ((a : ReconstructedHilbert S) + (b : ReconstructedHilbert S)) = fV a + fV b
          rw [← UniformSpace.Completion.coe_add, hfV_coe, hfV_coe, hfV_coe, map_add]
      map_smul' := fun c u => UniformSpace.Completion.induction_on u
        (isClosed_eq (hfV_cont.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hfV_cont))
        fun a => by
          change fV (c • (a : ReconstructedHilbert S)) = c • fV a
          rw [← UniformSpace.Completion.coe_smul, hfV_coe, hfV_coe, map_smul]
      norm_map' := fun u => UniformSpace.Completion.induction_on u
        (isClosed_eq (continuous_norm.comp hfV_cont) continuous_norm) fun a => by
          change ‖fV a‖ = ‖(a : ReconstructedHilbert S)‖
          rw [hfV_coe, UniformSpace.Completion.norm_coe, V₀.norm_map] }
  have hV_embed (x : BorchersAlg d) : V_li (gnsEmbed S x) = evalAlg x := hfV_coe (gnsQuotMk S x)
  have hV_word (w : ReconWord d) :
      V_li (gnsWordVec S w) = (evalPureStarWord F.toPureWightmanField4D w : H) :=
    (hV_embed (wordSingle w)).trans (hevalAlg_word w)
  have hsurj : Function.Surjective V_li := by
    have hclosed : IsClosed (Set.range V_li) := V_li.isometry.isClosedEmbedding.isClosed_range
    have hsub : (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D Set.univ) : Set H) ⊆
        Set.range V_li := by
      have hspan_le : Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D Set.univ) ≤
          LinearMap.range V_li.toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w, _, rfl⟩
        exact ⟨gnsWordVec S w, hV_word w⟩
      exact hspan_le
    have hdense : Dense (Set.range V_li) := F.vacuum_cyclic.mono hsub
    have huniv : Set.range V_li = Set.univ := by rw [← hclosed.closure_eq, hdense.closure_eq]
    intro y; exact Set.mem_range.mp (huniv.symm ▸ Set.mem_univ y)
  let V : ReconstructedHilbert S ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective V_li hsurj
  have hV_apply (ψ : ReconstructedHilbert S) : V ψ = V_li ψ := rfl
  have hV_poinc (g : PoincareCover) (ψ : ReconstructedHilbert S) :
      V ((reconstructStandardWightmanField S).U g ψ) = F.U g (V ψ) := by
    have hword (w : ReconWord d) :
        V (reconstructedU S g (gnsWordVec S w)) = F.U g (V (gnsWordVec S w)) := by
      let n : ℕ := w.length
      let b : Fin n → Bool := fun i => w[i.1].1
      let α : Fin n → Fin d := fun i => w[i.1].2.1
      let f : Fin n → TestFn4D := fun i => w[i.1].2.2
      have hw : w = List.ofFn fun i : Fin n => (b i, α i, f i) :=
        List.ext_getElem (by simp [n]) fun i _ _ => by simp [b, α, f]
      rw [hV_apply, hV_apply, hV_word]
      dsimp only [gnsWordVec]
      rw [reconstructedU_embed, poincareAlgAct_wordSingle, hw, poincareWordAct_ofFn, map_sum, map_sum,
        evalPureStarWord_poincare_covariant]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_smul, map_smul, hV_embed, hevalAlg_word]
    have hdom (v : ReconstructedHilbert S) (hv : v ∈ reconstructedDomain S) :
        V (reconstructedU S g v) = F.U g (V v) := by
      rcases hv with ⟨x, rfl⟩
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | single w c =>
        have hx : Finsupp.single w c = c • wordSingle w := by simp [wordSingle]
        rw [hx, map_smul, map_smul, map_smul, map_smul, map_smul]
        exact congrArg (c • ·) (hword w)
    exact congrFun (Continuous.ext_on (reconstructedDomain_dense S)
      (V.continuous.comp (reconstructedU S g).continuous)
      ((F.U g).continuous.comp V.continuous) hdom) ψ
  have hV_field (b : Bool) (α : Fin d) (f : TestFn4D)
      (ψ : (reconstructStandardWightmanField S).domain) :
      ∃ hmem : V (ψ : ReconstructedHilbert S) ∈ F.domain,
        V (pureFieldOrAdj (reconstructStandardWightmanField S).toPureWightmanField4D b α f ψ :
            ReconstructedHilbert S) =
          (pureFieldOrAdj F.toPureWightmanField4D b α f ⟨V (ψ : ReconstructedHilbert S), hmem⟩ : H) := by
    rcases ψ with ⟨_, ⟨x, rfl⟩⟩
    have hmem : V (gnsEmbed S x) ∈ F.domain := by
      rw [hV_apply, hV_embed, hevalAlg_coe]; exact (evalAlgDom x).2
    refine ⟨hmem, ?_⟩
    have hdom_eq : (⟨V (gnsEmbed S x), hmem⟩ : F.domain) = evalAlgDom x :=
      Subtype.ext (by change V (gnsEmbed S x) = (evalAlgDom x : H); rw [hV_apply, hV_embed, hevalAlg_coe])
    rw [hdom_eq]
    have hleft : (pureFieldOrAdj (reconstructPureWightmanField S) b α f
        ⟨gnsEmbed S x, gnsEmbed_mem_domain S x⟩ : ReconstructedHilbert S) =
        gnsEmbed S (leftMulAlg b α f x) := by
      cases b
      · exact reconstructedFieldOrAdj_embed S false α f x
      · exact reconstructedFieldOrAdj_embed S true α f x
    change V (pureFieldOrAdj (reconstructPureWightmanField S) b α f
      ⟨gnsEmbed S x, gnsEmbed_mem_domain S x⟩ : ReconstructedHilbert S) = _
    rw [hleft, hV_apply, hV_embed]
    clear hmem hdom_eq hleft
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, Submodule.coe_add, ih₁, ih₂]
    | single w c =>
      rw [leftMulAlg_single]
      simp only [evalAlg, evalAlgDom, Finsupp.linearCombination_single, map_smul,
        Submodule.coe_smul_of_tower]
      rfl
  refine ⟨V, ⟨hV_word [], hV_poinc, fun w => by
    change V (evalPureStarWord (reconstructPureWightmanField S) w : ReconstructedHilbert S) = _
    rw [evalPureStarWord_reconstruct]; exact hV_word w, hV_field⟩, fun V' hV' => ?_⟩
  refine LinearIsometryEquiv.ext fun ψ => ?_
  have hdom (v : ReconstructedHilbert S) (hv : v ∈ reconstructedDomain S) : V' v = V v := by
    rcases hv with ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | single w c =>
      have hx : Finsupp.single w c = c • wordSingle w := by simp [wordSingle]
      rw [hx, map_smul, map_smul, map_smul]
      congr 1
      have hw1 := hV'.2.2.1 w
      change V' (evalPureStarWord (reconstructPureWightmanField S) w : ReconstructedHilbert S) = _ at hw1
      rw [evalPureStarWord_reconstruct] at hw1
      exact hw1.trans (hV_word w).symm
  exact congrFun (Continuous.ext_on (reconstructedDomain_dense S) V'.continuous V.continuous hdom) ψ

/-! ### Section 4: Automatic Corollaries (Reeh–Schlieder, Spin–Statistics, & Dynamical CPT) -/

/-- **Automatic Reeh–Schlieder Theorem for Reconstructed Wightman Fields:**
Directly inherits local `*-algebra` cyclicity and bounded/unbounded separability for every
nonempty open region `𝒪 ⊆ ℝ⁴`. -/
theorem reconstructStandardWightmanField_reeh_schlieder {𝒪 : Set Momentum}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    let F := reconstructStandardWightmanField S
    Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) :
      Set (ReconstructedHilbert S)) ∧
    (∀ A : ReconstructedHilbert S →L[ℂ] ReconstructedHilbert S,
      A F.Ω = 0 →
      (∀ (b : Bool) (α : Fin d) (g : TestFn4D), Function.support g ⊆ 𝒪 →
        (∀ u v : F.domain, ⟪(v : ReconstructedHilbert S), A (pureFieldOrAdj F.toPureWightmanField4D b α g u : ReconstructedHilbert S)⟫_ℂ =
            ⟪(pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn g) v : ReconstructedHilbert S), A (u : ReconstructedHilbert S)⟫_ℂ) ∨
        (∀ u v : F.domain, ⟪(v : ReconstructedHilbert S), A (pureFieldOrAdj F.toPureWightmanField4D b α g u : ReconstructedHilbert S)⟫_ℂ =
            -⟪(pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn g) v : ReconstructedHilbert S), A (u : ReconstructedHilbert S)⟫_ℂ)) →
      A = 0) :=
  let hmst := standardWightman_reeh_schlieder_master (reconstructStandardWightmanField S) h𝒪_open h𝒪_ne
  ⟨hmst.1, hmst.2.1⟩

/-- **Automatic 4D Spin–Statistics Theorem for Reconstructed Wightman Fields (Bosons):**
Distributional spacelike anticommutativity for an integer-spin holomorphic representation forces
the reconstructed field to vanish identically and collapses `ReconstructedHilbert S` to `ℂ · Ω`. -/
theorem reconstructStandardWightmanField_spin_statistics_boson
    (hρ : IsHolomorphicSpinorRep ρ) (hev : Even ρ.parity) (hanti : DistSpacelikeAnticomm S) :
    let F := reconstructStandardWightmanField S
    (∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
    (∀ v : ReconstructedHilbert S, v ∈ Submodule.span ℂ {F.Ω}) ∧
    Module.rank ℂ (ReconstructedHilbert S) = 1 ∧
    ¬ (2 ≤ Module.rank ℂ (ReconstructedHilbert S)) :=
  have hop := reconstructStandardWightmanField_anticomm S hanti
  let hc := standardWightman_spin_statistics_boson_collapse hρ (reconstructStandardWightmanField S) hev hop
  ⟨standardWightman_spin_statistics_boson hρ (reconstructStandardWightmanField S) hev hop,
    hc.1, hc.2.1, hc.2.2.2⟩

/-- **Automatic 4D Spin–Statistics Theorem for Reconstructed Wightman Fields (Fermions):**
Distributional spacelike commutativity for a half-integer-spin holomorphic representation forces
the reconstructed field to vanish identically and collapses `ReconstructedHilbert S` to `ℂ · Ω`. -/
theorem reconstructStandardWightmanField_spin_statistics_fermion
    (hρ : IsHolomorphicSpinorRep ρ) (hodd : Odd ρ.parity) (hcomm : DistSpacelikeComm S) :
    let F := reconstructStandardWightmanField S
    (∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
    (∀ v : ReconstructedHilbert S, v ∈ Submodule.span ℂ {F.Ω}) ∧
    Module.rank ℂ (ReconstructedHilbert S) = 1 ∧
    ¬ (2 ≤ Module.rank ℂ (ReconstructedHilbert S)) :=
  have hop := reconstructStandardWightmanField_comm S hcomm
  let hc := standardWightman_spin_statistics_fermion_collapse hρ (reconstructStandardWightmanField S) hodd hop
  ⟨standardWightman_spin_statistics_fermion hρ (reconstructStandardWightmanField S) hodd hop,
    hc.1, hc.2.1, hc.2.2.2⟩

/-- **Automatic General-Spinor Operator-Level Dynamical CPT Theorem for Reconstructed Fields:**
Distributional right-statistics locality + `IsHolomorphicSpinorRep ρ` yields the antiunitary CPT
operator `Θ : ReconstructedHilbert S ≃ₗᵢ⋆[ℂ] ReconstructedHilbert S` with vacuum invariance,
Poincaré CPT covariance, exact field/adjoint CPT transformation, and `Θ² = (-1)^(ρ.parity * F)`. -/
theorem reconstructStandardWightmanField_dynamical_cpt
    (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : (Even ρ.parity → DistSpacelikeComm S) ∧ (Odd ρ.parity → DistSpacelikeAnticomm S)) :
    let F := reconstructStandardWightmanField S
    ∃ Θ : ReconstructedHilbert S ≃ₗᵢ⋆[ℂ] ReconstructedHilbert S,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert S),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (Even ρ.parity → ∀ ψ : ReconstructedHilbert S, Θ (Θ ψ) = ψ) ∧
      (Odd ρ.parity → ∀ w : BorchersWord d,
        Θ (Θ (evalPureStarWord F.toPureWightmanField4D w : ReconstructedHilbert S)) =
          ((-1 : ℂ) ^ w.length) • (evalPureStarWord F.toPureWightmanField4D w : ReconstructedHilbert S)) := by
  have hop : RightStatisticsLocality (reconstructStandardWightmanField S) :=
    ⟨fun hev => reconstructStandardWightmanField_comm S (hloc.1 hev),
     fun hodd => reconstructStandardWightmanField_anticomm S (hloc.2 hodd)⟩
  have hmst := unconditional_general_spinor_dynamical_cpt (reconstructStandardWightmanField S) hρ hop
  exact ⟨generalCptOp (reconstructStandardWightmanField S) hρ hop,
    hmst.1, hmst.2.1, hmst.2.2.1, hmst.2.2.2.2.1, hmst.2.2.2.2.2⟩

end Reconstruction

/-! ### Section 5: Non-Vacuous Round-Trip Witnesses (Free Massive Klein–Gordon & Free Massive Dirac) -/

/-- **Non-Vacuous Bosonic Round-Trip Witness — 4D Free Massive Klein–Gordon (`m > 0`):**
Extracts `S := toWightmanDistSystem (freeScalarStandardWightmanField hm)`, verifies distributional
spacelike commutativity and a strictly non-zero 2-point difference distribution, reconstructs
`F' := reconstructStandardWightmanField S`, verifies exact reproduction of all `n`-point
distributions, and exhibits the unique unitary equivalence
`V : ReconstructedHilbert S ≃ₗᵢ[ℂ] BosonicFockHilbert m` back to the bosonic Fock space. -/
theorem freeScalar_wightman_reconstruction_roundtrip {m : ℝ} (hm : 0 < m) :
    let F := freeScalarStandardWightmanField hm
    let S := toWightmanDistSystem F
    let F' := reconstructStandardWightmanField S
    DistSpacelikeComm S ∧
    (∃ G : SchwartzConfig 1, S.diffDist ![true, false] ![0, 0] G ≠ 0) ∧
    (∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 1), wightmanDist F' b α = wightmanDist F b α) ∧
    (∃! V : ReconstructedHilbert S ≃ₗᵢ[ℂ] BosonicFockHilbert m,
      V F'.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert S), V (F'.U g ψ) = F.U g (V ψ)) ∧
      (∀ w : ReconWord 1,
        V (evalPureStarWord F'.toPureWightmanField4D w : ReconstructedHilbert S) =
          (evalPureStarWord F.toPureWightmanField4D w : BosonicFockHilbert m)) ∧
      (∀ (b : Bool) (α : Fin 1) (f : TestFn4D) (ψ : F'.domain),
        ∃ hmem : V (ψ : ReconstructedHilbert S) ∈ F.domain,
          V (pureFieldOrAdj F'.toPureWightmanField4D b α f ψ : ReconstructedHilbert S) =
            (pureFieldOrAdj F.toPureWightmanField4D b α f ⟨V (ψ : ReconstructedHilbert S), hmem⟩ :
              BosonicFockHilbert m))) :=
  ⟨toWightmanDistSystem_comm (freeScalarStandardWightmanField hm)
      (freeScalarPureWightmanField_star_comm hm),
   (freeScalar_wightmanDiffDist_instantiation hm).2,
   fun b α => wightmanDist_reconstructStandardWightmanField (toWightmanDistSystem _) b α,
   reconstructStandardWightmanField_unique_unitary (toWightmanDistSystem _)
      (freeScalarStandardWightmanField hm) fun _ _ => rfl⟩

/-- **Non-Vacuous Fermionic Round-Trip Witness — 4D Free Massive Dirac (`m > 0`):**
Extracts `S := toWightmanDistSystem (freeDiracStandardWightmanField hm)` (`diracSpinorRep4D`,
`d = 4`), verifies distributional spacelike anticommutativity and a strictly non-zero 2-point
difference distribution, reconstructs `F' := reconstructStandardWightmanField S`, verifies exact
reproduction of all `n`-point distributions, and exhibits the unique unitary equivalence
`V : ReconstructedHilbert S ≃ₗᵢ[ℂ] FermionicFockHilbert m` back to the fermionic Fock space. -/
theorem freeDirac_wightman_reconstruction_roundtrip {m : ℝ} (hm : 0 < m) :
    let F := freeDiracStandardWightmanField hm
    let S := toWightmanDistSystem F
    let F' := reconstructStandardWightmanField S
    DistSpacelikeAnticomm S ∧
    (∃ G : SchwartzConfig 1, S.diffDist ![true, false] ![0, 0] G ≠ 0) ∧
    (∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 4), wightmanDist F' b α = wightmanDist F b α) ∧
    (∃! V : ReconstructedHilbert S ≃ₗᵢ[ℂ] FermionicFockHilbert m,
      V F'.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert S), V (F'.U g ψ) = F.U g (V ψ)) ∧
      (∀ w : ReconWord 4,
        V (evalPureStarWord F'.toPureWightmanField4D w : ReconstructedHilbert S) =
          (evalPureStarWord F.toPureWightmanField4D w : FermionicFockHilbert m)) ∧
      (∀ (b : Bool) (α : Fin 4) (f : TestFn4D) (ψ : F'.domain),
        ∃ hmem : V (ψ : ReconstructedHilbert S) ∈ F.domain,
          V (pureFieldOrAdj F'.toPureWightmanField4D b α f ψ : ReconstructedHilbert S) =
            (pureFieldOrAdj F.toPureWightmanField4D b α f ⟨V (ψ : ReconstructedHilbert S), hmem⟩ :
              FermionicFockHilbert m))) :=
  ⟨toWightmanDistSystem_anticomm (freeDiracStandardWightmanField hm)
      (freeDiracPureWightmanField_star_anticomm hm),
   (freeDirac_wightmanDiffDist_instantiation hm).2,
   fun b α => wightmanDist_reconstructStandardWightmanField (toWightmanDistSystem _) b α,
   reconstructStandardWightmanField_unique_unitary (toWightmanDistSystem _)
      (freeDiracStandardWightmanField hm) fun _ _ => rfl⟩

end
end SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
