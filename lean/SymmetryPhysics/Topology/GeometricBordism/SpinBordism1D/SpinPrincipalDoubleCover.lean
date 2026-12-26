/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinEmbeddingAndLocalSections
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TopCoverAndPushUT

/-!
# Principal `Spin(k)` Bundles to Smooth Double Covers

Provides the shared geometric double-cover infrastructure used by both the 1-dimensional and
2-dimensional bridges from `spinStructure k N m` to geometric spin manifolds and bordisms:

1. **Stiefel unpadding (`stiefel_tail_zero_of_normalGaussMap`,
   `stiefel_orth_tangent_of_normalGaussMap`, `unpadStiefel`):**
   extracts a `Stiefel k d` frame from any `F : Stiefel k N` whose Grassmannian projection equals
   `normalGaussMap n e himm hN x`.
2. **Continuous orbit division (`exists_continuous_spinDivision`):**
   constructs the continuous division map on `SpinGroup k`-orbit pairs in `SpinPrincipal k N m`
   using compactness and freeness (`spinTotal_action_free`).
3. **Generic principal-to-double-cover functor (`spinDoubleCoverOfEquivFrame`):**
   given any compact Hausdorff smooth manifold `X`, a classifying map
   `b : C(X, (spinStructure k N m).B)`, an index embedding `ι : Fin k ↪ Fin d`, and a continuous
   `SpinGroup k`-equivariant map into `SO(d)`, builds a `SmoothDoubleCover.{0} I X` via
   `SmoothDoubleCover.ofTopDoubleCover` and the local sections from
   `SpinEmbeddingAndLocalSections`.
-/

noncomputable section

open Matrix Set Metric Topology Manifold ContDiff CliffordAlgebra
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Stiefel Unpadding and Continuous `SpinGroup` Division -/

abbrev SpinPrincipal (k N m : ℕ) :=
  PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
    (RealSpinorSphere k (m + 1)) N

lemma sum_fin_pad_zero {d N : ℕ} (hN : d ≤ N) (f : Fin N → ℝ)
    (h0 : ∀ i : Fin N, d ≤ i.1 → f i = 0) :
    ∑ i : Fin N, f i = ∑ r : Fin d, f ⟨r.1, lt_of_lt_of_le r.2 hN⟩ := by
  let e : Fin (d + (N - d)) ≃ Fin N := finCongr (Nat.add_sub_of_le hN)
  rw [← e.sum_comp, Fin.sum_univ_add]
  have h2 : ∑ j : Fin (N - d), f (e (Fin.natAdd d j)) = 0 :=
    Finset.sum_eq_zero fun j _ => h0 _ (by simp [e])
  rw [h2, add_zero]; exact Finset.sum_congr rfl fun r _ => congrArg f (Fin.ext (by simp [e]))

lemma stiefel_tail_zero_of_normalGaussMap {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (himm : ∀ x : M, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) {x : M} {F : Stiefel k N}
    (hF : stiefelToGr F = normalGaussMap n e himm hN x) {i : Fin N} (hi : n + k ≤ i.1) (a : Fin k) :
    F.1 i a = 0 := by
  have hdiag : (F.1 * F.1ᵀ) i i = 0 := by
    rw [show F.1 * F.1ᵀ = normalProjMatrix n e hN x from congrArg Subtype.val hF]
    change (padVec hN (normalProj n e x (projVec hN (EuclideanSpace.single i 1)))) i = 0
    rw [projVec_single_ge hN hi, map_zero, map_zero]; rfl
  have hsum : ∑ b : Fin k, F.1 i b ^ 2 = 0 := by simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hdiag
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (F.1 i b)).mp hsum a (Finset.mem_univ a))

lemma stiefel_orth_tangent_of_normalGaussMap {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (himm : ∀ x : M, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) {x : M} {F : Stiefel k N}
    (hF : stiefelToGr F = normalGaussMap n e himm hN x)
    {v : EuclideanSpace ℝ (Fin (n + k))} (hv : v ∈ tangentSubspace n e x) (a : Fin k) :
    ⟪v, projVec hN (stiefelCol F a)⟫ = 0 := by
  have hnp0 : normalProj n e x v = 0 := by
    rw [normalProj_eq_id_sub, _root_.sub_apply, ContinuousLinearMap.id_apply,
      Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
  have hzero : (F.1 * F.1ᵀ) *ᵥ (padVec hN v : Fin N → ℝ) = 0 := by
    rw [show F.1 * F.1ᵀ = normalProjMatrix n e hN x from congrArg Subtype.val hF, normalProjMatrix_mulVec]
    simp only [normalProjOp, ContinuousLinearMap.comp_apply, projVec_padVec, hnp0, map_zero]; rfl
  have hft : F.1ᵀ *ᵥ (padVec hN v : Fin N → ℝ) = 0 := by
    calc F.1ᵀ *ᵥ (padVec hN v : Fin N → ℝ)
        = (F.1ᵀ * F.1) *ᵥ (F.1ᵀ *ᵥ (padVec hN v : Fin N → ℝ)) := by rw [F.2, Matrix.one_mulVec]
      _ = F.1ᵀ *ᵥ ((F.1 * F.1ᵀ) *ᵥ (padVec hN v : Fin N → ℝ)) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have hsum : ∑ i : Fin N, F.1 i a * padVec hN v i = ∑ r : Fin (n + k), F.1 ⟨r.1, lt_of_lt_of_le r.2 hN⟩ a * v r := by
    rw [sum_fin_pad_zero hN _ fun i hi => by rw [padVec_apply_ge hN v hi, mul_zero]]
    exact Finset.sum_congr rfl fun r _ => by rw [padVec_apply_lt hN v r.2]
  have hinner : ⟪v, projVec hN (stiefelCol F a)⟫ = ∑ r : Fin (n + k), F.1 ⟨r.1, lt_of_lt_of_le r.2 hN⟩ a * v r := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun r _ => by simp [projVec, stiefelCol]
  rw [hinner, ← hsum]; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hft a

/-- Extract the top `d × k` block of `F : Stiefel k N` when rows `≥ d` vanish. -/
def unpadStiefel {k d N : ℕ} (hN : d ≤ N) (F : Stiefel k N)
    (h0 : ∀ i : Fin N, d ≤ i.1 → ∀ a, F.1 i a = 0) : Stiefel k d :=
  ⟨Matrix.of fun r a => F.1 ⟨r.1, lt_of_lt_of_le r.2 hN⟩ a, by
    ext a b
    have hF := congrFun (congrFun F.2 a) b; rw [Matrix.mul_apply] at hF
    rw [Matrix.mul_apply, ← hF, sum_fin_pad_zero hN _ fun i hi => by simp [Matrix.transpose_apply, h0 i hi a]]
    rfl⟩

@[simp] lemma unpadStiefel_apply {k d N : ℕ} (hN : d ≤ N) (F : Stiefel k N)
    (h0 : ∀ i : Fin N, d ≤ i.1 → ∀ a, F.1 i a = 0) (r : Fin d) (a : Fin k) :
    (unpadStiefel hN F h0).1 r a = F.1 ⟨r.1, lt_of_lt_of_le r.2 hN⟩ a := rfl

lemma stiefelCol_unpadStiefel {k d N : ℕ} (hN : d ≤ N) (F : Stiefel k N)
    (h0 : ∀ i : Fin N, d ≤ i.1 → ∀ a, F.1 i a = 0) (a : Fin k) :
    stiefelCol (unpadStiefel hN F h0) a = projVec hN (stiefelCol F a) := PiLp.ext fun _ => rfl

/-- Orbit pairs in `SpinPrincipal k N m`. -/
abbrev spinOrbitPair (k N m : ℕ) :=
  {q : SpinPrincipal k N m × SpinPrincipal k N m // ∃ g : SpinGroup k, g • q.1 = q.2}

lemma exists_continuous_spinDivision (k N m : ℕ) :
    ∃ div : spinOrbitPair k N m → SpinGroup k,
      Continuous div ∧ ∀ q : spinOrbitPair k N m, div q • q.1.1 = q.1.2 := by
  have hρ : Continuous ((soToOrthogonal k).comp (spinToSO k)) :=
    (continuous_soToOrthogonal k).comp (continuous_spinToSO k)
  let _ : ContinuousSMul (SpinGroup k) (SpinPrincipal k N m) := continuousSMul_principalTotal hρ
  let _ : CompactSpace (SpinPrincipal k N m) := principalTotalHomeoProd.symm.compactSpace
  let _ : T2Space (SpinPrincipal k N m) := principalTotalHomeoProd.symm.t2Space
  let Φ : SpinGroup k × SpinPrincipal k N m → SpinPrincipal k N m × SpinPrincipal k N m := fun gp => (gp.2, gp.1 • gp.2)
  have hΦ_inj : Function.Injective Φ := fun ⟨g₁, p₁⟩ ⟨g₂, p₂⟩ h => by
    have hp : p₁ = p₂ := congrArg Prod.fst h; subst hp
    have hg : g₂⁻¹ * g₁ = 1 := spinTotal_action_free (g := g₂⁻¹ * g₁) (p := p₁)
      (by rw [mul_smul, show g₁ • p₁ = g₂ • p₁ from congrArg Prod.snd h, inv_smul_smul])
    exact Prod.ext (by simpa [mul_assoc] using congrArg (g₂ * ·) hg) rfl
  let eΦ := ((continuous_snd.prodMk (continuous_fst.smul continuous_snd)).isClosedEmbedding hΦ_inj).isEmbedding.toHomeomorph
  have hmem : ∀ q : spinOrbitPair k N m, q.1 ∈ Set.range Φ := fun ⟨⟨p₁, p₂⟩, g, hg⟩ => ⟨(g, p₁), Prod.ext rfl hg⟩
  refine ⟨fun q => (eΦ.symm ⟨q.1, hmem q⟩).1,
    continuous_fst.comp (eΦ.symm.continuous.comp (continuous_subtype_val.subtype_mk hmem)), fun q => ?_⟩
  have hspec := congrArg Subtype.val (eΦ.apply_symm_apply ⟨q.1, hmem q⟩)
  have hp1 : (eΦ.symm ⟨q.1, hmem q⟩).2 = q.1.1 := congrArg Prod.fst hspec
  have hp2 : (eΦ.symm ⟨q.1, hmem q⟩).1 • (eΦ.symm ⟨q.1, hmem q⟩).2 = q.1.2 := congrArg Prod.snd hspec
  rwa [hp1] at hp2

/-! ### 2. Generic Principal-to-Double-Cover Functor `spinDoubleCoverOfEquivFrame` -/

section EquivFrameCover

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {k N m d : ℕ} (ι : Fin k ↪ Fin d) (b : C(X, (spinStructure k N m).B))

/-- Base pairs `(x, p)` with `Quotient.mk _ p = b x`. -/
abbrev SpinLiftFiber (b : C(X, (spinStructure k N m).B)) :=
  {xp : X × SpinPrincipal k N m // Quotient.mk _ xp.2 = b xp.1}

/-- Orbit equality helper for `SpinPrincipal k N m`. -/
lemma spinPrincipal_mk_smul {k N m : ℕ} (p : SpinPrincipal k N m) (g : SpinGroup k) :
    (Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) (g • p) :
      (spinStructure k N m).B) = Quotient.mk _ p :=
  Quotient.sound (s := MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨g, rfl⟩

/-- Pre-quotient space of lifted `SpinGroup d` frames over `b : C(X, BSpin)`. -/
abbrev SpinCoverPre (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ)) :=
  {t : SpinLiftFiber b × SpinGroup d // spinToSO d t.2 = M t.1}

/-- Orbit equivalence relation on `SpinCoverPre b M`. -/
def spinCoverPreSetoid (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (_hM_eq : ∀ (xp : SpinLiftFiber b) (g : SpinGroup k),
      M ⟨(xp.1.1, g • xp.1.2), (spinPrincipal_mk_smul xp.1.2 g).trans xp.2⟩ =
        M xp * (spinToSO d (spinEmbed ι g))⁻¹) : Setoid (SpinCoverPre b M) where
  r t₁ t₂ := t₁.1.1.1.1 = t₂.1.1.1.1 ∧
    ∃ g : SpinGroup k, g • t₁.1.1.1.2 = t₂.1.1.1.2 ∧ t₁.1.2 * (spinEmbed ι g)⁻¹ = t₂.1.2
  iseqv := ⟨fun _ => ⟨rfl, 1, one_smul _ _, by simp⟩,
    fun ⟨hx, g, hp, hh⟩ => ⟨hx.symm, g⁻¹, by rw [← hp, inv_smul_smul],
      by rw [← hh, map_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one]⟩,
    fun ⟨hx1, g₁, hp1, hh1⟩ ⟨hx2, g₂, hp2, hh2⟩ => ⟨hx1.trans hx2, g₂ * g₁, by rw [mul_smul, hp1, hp2], by
      rw [map_mul, _root_.mul_inv_rev, ← mul_assoc, hh1, hh2]⟩⟩

lemma spin_neg_one_ne_one (d : ℕ) : (-1 : SpinGroup d) ≠ 1 := fun h => by
  have h1 : (-1 : RealClifford false d) = 1 := congrArg (fun g : SpinGroup d => g.1.1) h
  have h2 := congrArg (fun z => cliffordEquivSpinor false d z ∅) h1
  rw [map_neg] at h2
  have hv : cliffordEquivSpinor false d 1 ∅ = (1 : ℝ) := by
    change cliffordRep false d 1 (vacSpinor d) ∅ = 1; simp [vacSpinor]
  have hneg : (-cliffordEquivSpinor false d 1) ∅ = -(cliffordEquivSpinor false d 1 ∅) := rfl
  rw [hneg, hv] at h2; norm_num at h2

lemma spin_neg_eq_mul_neg_one {d : ℕ} (h : SpinGroup d) : -h = h * (-1) :=
  Subtype.ext (Subtype.ext (by change -h.1.1 = h.1.1 * (-1); simp))

lemma spin_neg_mul {d : ℕ} (h₁ h₂ : SpinGroup d) : (-h₁) * h₂ = -(h₁ * h₂) :=
  Subtype.ext (Subtype.ext (by change -(h₁.1.1) * h₂.1.1 = -(h₁.1.1 * h₂.1.1); exact neg_mul _ _))

lemma continuous_spin_neg (d : ℕ) : Continuous (fun h : SpinGroup d => -h) :=
  (((continuous_endo_realClifford false (-LinearMap.id)).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

private def spinCoverProj (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : ∀ (xp : SpinLiftFiber b) (g : SpinGroup k),
      M ⟨(xp.1.1, g • xp.1.2), (spinPrincipal_mk_smul xp.1.2 g).trans xp.2⟩ =
        M xp * (spinToSO d (spinEmbed ι g))⁻¹) :
    Quotient (spinCoverPreSetoid ι b M hM_eq) → X :=
  Quotient.lift (fun t => t.1.1.1.1) fun _ _ h => h.1

private def spinCoverDeckPre (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ)) :
    SpinCoverPre b M → SpinCoverPre b M := fun t =>
  ⟨(t.1.1, -t.1.2), by
    rw [spin_neg_eq_mul_neg_one, map_mul, (spinToSO_eq_one_iff (-1 : SpinGroup d)).mpr (Or.inr rfl), mul_one, t.2]⟩

private def spinCoverDeck (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : ∀ (xp : SpinLiftFiber b) (g : SpinGroup k),
      M ⟨(xp.1.1, g • xp.1.2), (spinPrincipal_mk_smul xp.1.2 g).trans xp.2⟩ =
        M xp * (spinToSO d (spinEmbed ι g))⁻¹) :
    Quotient (spinCoverPreSetoid ι b M hM_eq) → Quotient (spinCoverPreSetoid ι b M hM_eq) :=
  Quotient.lift (fun t => Quotient.mk (spinCoverPreSetoid ι b M hM_eq) (spinCoverDeckPre b M t))
    fun t₁ t₂ ⟨hx, g, hp, hh⟩ => Quotient.sound (s := spinCoverPreSetoid ι b M hM_eq)
      ⟨hx, g, hp, by change (-t₁.1.2) * (spinEmbed ι g)⁻¹ = -t₂.1.2; rw [spin_neg_mul, hh]⟩

omit [T2Space X] [CompactSpace X] in
private lemma spinCoverPre_local (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : ∀ (xp : SpinLiftFiber b) (g : SpinGroup k),
      M ⟨(xp.1.1, g • xp.1.2), (spinPrincipal_mk_smul xp.1.2 g).trans xp.2⟩ =
        M xp * (spinToSO d (spinEmbed ι g))⁻¹) :
    ∀ q₀ : Quotient (spinCoverPreSetoid ι b M hM_eq),
      ∃ φ : OpenPartialHomeomorph (Quotient (spinCoverPreSetoid ι b M hM_eq)) X,
        q₀ ∈ φ.source ∧ Set.EqOn (spinCoverProj ι b M hM_eq) φ φ.source := by
  intro q₀
  let S := spinCoverPreSetoid ι b M hM_eq
  let proj : Quotient S → X := spinCoverProj ι b M hM_eq
  refine Quotient.inductionOn q₀ fun t₀ => ?_
  obtain ⟨div, hdiv_cont, hdiv_spec⟩ := exists_continuous_spinDivision k N m
  let x₀ := t₀.1.1.1.1; let p₀ := t₀.1.1.1.2; let h₀ := t₀.1.2
  obtain ⟨U_B, σ_B, hU_B_open, hb₀, hσ_B_cont, hσ_B_0, hσ_B_sec⟩ := exists_local_section_spinPrincipal k N m p₀
  rw [t₀.1.1.2] at hb₀ hσ_B_0
  let W_B : Set X := b ⁻¹' U_B
  let liftB : W_B → SpinLiftFiber b := fun x => ⟨(x.1, σ_B (b x.1)), hσ_B_sec (b x.1) x.2⟩
  have hliftB_cont : Continuous liftB :=
    (continuous_subtype_val.prodMk ((continuousOn_iff_continuous_domRestrict.mp hσ_B_cont).comp
      ((b.continuous.comp continuous_subtype_val).subtype_mk fun x => x.2))).subtype_mk _
  obtain ⟨U_SO, σ_SO, hU_SO_open, hM₀, hσ_SO_cont, hσ_SO_0, hσ_SO_sec⟩ := exists_local_section_spinToSO d h₀
  rw [t₀.2] at hM₀ hσ_SO_0
  let W : Set X := {x | ∃ hx : x ∈ W_B, M (liftB ⟨x, hx⟩) ∈ U_SO}
  have hW_open : IsOpen W := by
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp (hU_SO_open.preimage (M.continuous.comp hliftB_cont))
    have hEq : W = W_B ∩ O := by
      ext x; exact ⟨fun ⟨hx, hM⟩ => ⟨hx, (Set.ext_iff.mp hOeq ⟨x, hx⟩).mpr hM⟩,
        fun ⟨hx, hOx⟩ => ⟨hx, (Set.ext_iff.mp hOeq ⟨x, hx⟩).mp hOx⟩⟩
    exact hEq ▸ (hU_B_open.preimage b.continuous).inter hOo
  have hx₀_W : x₀ ∈ W := ⟨hb₀, by rw [show liftB ⟨x₀, hb₀⟩ = t₀.1.1 from Subtype.ext (Prod.ext rfl hσ_B_0)]; exact hM₀⟩
  let sec : W → Quotient S := fun x => Quotient.mk S ⟨(liftB ⟨x.1, x.2.1⟩, σ_SO (M (liftB ⟨x.1, x.2.1⟩))), hσ_SO_sec _ x.2.2⟩
  have hsec_cont : Continuous sec := by
    have hlbW : Continuous (fun x : W => liftB ⟨x.1, x.2.1⟩) := hliftB_cont.comp (continuous_subtype_val.subtype_mk fun x => x.2.1)
    exact continuous_quotient_mk'.comp ((hlbW.prodMk ((continuousOn_iff_continuous_domRestrict.mp hσ_SO_cont).comp
      ((M.continuous.comp hlbW).subtype_mk fun x => x.2.2))).subtype_mk _)
  have hV_open : IsOpen (Set.range sec) := by
    rw [isOpen_coinduced]
    let P₀ : Set (SpinCoverPre b M) := {t | t.1.1.1.1 ∈ W}
    let pairFun : P₀ → spinOrbitPair k N m := fun t => ⟨(t.1.1.1.1.2, σ_B (b t.1.1.1.1.1)), by
      obtain ⟨g, hg⟩ := Quotient.exact (t.1.1.1.2.trans (hσ_B_sec (b t.1.1.1.1.1) t.2.1).symm)
      exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩
    have hpair_cont : Continuous pairFun :=
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))).prodMk
        ((continuousOn_iff_continuous_domRestrict.mp hσ_B_cont).comp
          ((b.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp
            (continuous_subtype_val.comp continuous_subtype_val))))).subtype_mk fun t => t.2.1))).subtype_mk _
    let lhsFun : P₀ → SpinGroup d := fun t => t.1.1.2 * (spinEmbed ι (div (pairFun t)))⁻¹
    let rhsFun : P₀ → SpinGroup d := fun t => -(σ_SO (M (liftB ⟨t.1.1.1.1.1, t.2.1⟩)))
    have hlhs_cont : Continuous lhsFun :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).mul
        (((continuous_spinEmbed ι).comp (hdiv_cont.comp hpair_cont)).inv)
    have hrhs_cont : Continuous rhsFun := (continuous_spin_neg d).comp <|
      (continuousOn_iff_continuous_domRestrict.mp hσ_SO_cont).comp ((M.continuous.comp (hliftB_cont.comp
        ((continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_subtype_val)))).subtype_mk fun t => t.2.1))).subtype_mk fun t => t.2.2)
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp (isOpen_ne_fun hlhs_cont hrhs_cont)
    have hpre : Quotient.mk S ⁻¹' Set.range sec = P₀ ∩ O := by
      ext t; constructor
      · rintro ⟨⟨x, hxW⟩, hEq⟩; obtain ⟨hx, g, hp, hh⟩ := Quotient.exact hEq
        have hx' : x = t.1.1.1.1 := hx
        have htP : t ∈ P₀ := show t.1.1.1.1 ∈ W from hx' ▸ hxW
        refine ⟨htP, (Set.ext_iff.mp hOeq ⟨t, htP⟩).mpr ?_⟩
        have hdiv_eq : div (pairFun ⟨t, htP⟩) = g⁻¹ := by
          have hp' : g • σ_B (b x) = t.1.1.1.2 := hp
          have h1 : div (pairFun ⟨t, htP⟩) • t.1.1.1.2 = g⁻¹ • t.1.1.1.2 := by
            have hd := hdiv_spec (pairFun ⟨t, htP⟩); change _ = σ_B (b t.1.1.1.1) at hd
            rw [hd, ← hx', ← hp', inv_smul_smul]
          have h3 : g * div (pairFun ⟨t, htP⟩) = 1 :=
            spinTotal_action_free (g := g * div (pairFun ⟨t, htP⟩)) (p := t.1.1.1.2)
              (by rw [mul_smul, h1, smul_inv_smul])
          simpa [mul_assoc] using congrArg (g⁻¹ * ·) h3
        have hlhs : lhsFun ⟨t, htP⟩ = σ_SO (M (liftB ⟨t.1.1.1.1, htP.1⟩)) := by
          have hh' : σ_SO (M (liftB ⟨x, hxW.1⟩)) * (spinEmbed ι g)⁻¹ = t.1.2 := hh
          dsimp only [lhsFun]; rw [hdiv_eq, map_inv, inv_inv, ← hh', mul_assoc, inv_mul_cancel, mul_one]
          congr 2; exact Subtype.ext (Prod.ext hx' (congrArg (fun z => σ_B (b z)) hx'))
        change lhsFun ⟨t, htP⟩ ≠ rhsFun ⟨t, htP⟩; rw [hlhs]; intro hneg
        have h0 := congrArg ((σ_SO (M (liftB ⟨t.1.1.1.1, htP.1⟩)))⁻¹ * ·) (hneg.trans (spin_neg_eq_mul_neg_one _))
        rw [inv_mul_cancel, ← mul_assoc, inv_mul_cancel, one_mul] at h0; exact spin_neg_one_ne_one d h0.symm
      · rintro ⟨htP, hOt⟩
        have hne : lhsFun ⟨t, htP⟩ ≠ rhsFun ⟨t, htP⟩ := (Set.ext_iff.mp hOeq ⟨t, htP⟩).mp hOt
        let g := div (pairFun ⟨t, htP⟩)
        have hg : g • t.1.1.1.2 = σ_B (b t.1.1.1.1) := hdiv_spec (pairFun ⟨t, htP⟩)
        have hso : spinToSO d (lhsFun ⟨t, htP⟩) = spinToSO d (σ_SO (M (liftB ⟨t.1.1.1.1, htP.1⟩))) := by
          rw [hσ_SO_sec _ htP.2]; dsimp only [lhsFun]; rw [map_mul, map_inv, t.2, ← hM_eq t.1.1 g]
          congr 1; exact Subtype.ext (Prod.ext rfl hg)
        rcases (spinToSO_eq_one_iff ((σ_SO (M (liftB ⟨t.1.1.1.1, htP.1⟩)))⁻¹ * lhsFun ⟨t, htP⟩)).mp
            (by rw [map_mul, map_inv, hso, inv_mul_cancel]) with hpos | hneg
        · refine ⟨⟨t.1.1.1.1, htP⟩, (Quotient.sound (s := S) (a := t)
            (b := ⟨(liftB ⟨t.1.1.1.1, htP.1⟩, σ_SO (M (liftB ⟨t.1.1.1.1, htP.1⟩))), hσ_SO_sec _ htP.2⟩)
            ⟨rfl, g, hg, ?_⟩).symm⟩
          exact (by simpa [mul_assoc] using congrArg (σ_SO (M (liftB ⟨t.1.1.1.1, htP.1⟩)) * ·) hpos :
            lhsFun ⟨t, htP⟩ = σ_SO (M (liftB ⟨t.1.1.1.1, htP.1⟩)))
        · exfalso; apply hne; dsimp only [rhsFun]; rw [spin_neg_eq_mul_neg_one]
          simpa [mul_assoc] using congrArg (σ_SO (M (liftB ⟨t.1.1.1.1, htP.1⟩)) * ·) hneg
    exact hpre ▸ (hW_open.preimage (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))).inter hOo
  refine ⟨{
    toFun := proj, invFun := fun x => if hx : x ∈ W then sec ⟨x, hx⟩ else Quotient.mk S t₀
    source := Set.range sec, target := W
    map_source' := by rintro _ ⟨⟨x, hx⟩, rfl⟩; exact hx
    map_target' := fun x hx => ⟨⟨x, hx⟩, by simp [hx]⟩
    left_inv' := by rintro _ ⟨⟨x, hx⟩, rfl⟩; change (if h : x ∈ W then sec ⟨x, h⟩ else _) = sec ⟨x, hx⟩; rw [dif_pos hx]
    right_inv' := fun x hx => by change proj (if h : x ∈ W then sec ⟨x, h⟩ else _) = x; rw [dif_pos hx]; rfl
    open_source := hV_open, open_target := hW_open
    continuousOn_toFun := ((continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).quotient_lift _).continuousOn
    continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr
      (hsec_cont.congr fun x => by change sec x = if h : x.1 ∈ W then sec ⟨x.1, h⟩ else _; rw [dif_pos x.2]) },
    ⟨⟨x₀, hx₀_W⟩, Quotient.sound (s := S) ⟨rfl, 1, by simp only [one_smul]; exact hσ_B_0, by
      simp only [map_one, inv_one, mul_one]
      rw [show liftB ⟨x₀, hb₀⟩ = t₀.1.1 from Subtype.ext (Prod.ext rfl hσ_B_0), hσ_SO_0]⟩⟩,
    fun _ _ => rfl⟩

/-- Smooth 2-sheeted covering space over `X` induced by a continuous `SpinGroup k`-equivariant
framing `M : SpinLiftFiber b → SO(d)`. -/
def spinDoubleCoverOfEquivFrame (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : ∀ (xp : SpinLiftFiber b) (g : SpinGroup k),
      M ⟨(xp.1.1, g • xp.1.2), (spinPrincipal_mk_smul xp.1.2 g).trans xp.2⟩ =
        M xp * (spinToSO d (spinEmbed ι g))⁻¹) : SmoothDoubleCover.{0} I X :=
  SmoothDoubleCover.ofTopDoubleCover I (Quotient (spinCoverPreSetoid ι b M hM_eq))
    (spinCoverProj ι b M hM_eq) (spinCoverDeck ι b M hM_eq)
    ((continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).quotient_lift _)
    ((continuous_quotient_mk'.comp (((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_spin_neg d).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)).quotient_lift _)
    (fun q => Quotient.inductionOn q fun t =>
      congrArg (Quotient.mk (spinCoverPreSetoid ι b M hM_eq))
        (Subtype.ext (Prod.ext rfl (Subtype.ext (Subtype.ext (neg_neg t.1.2.1.1))))))
    (fun q => Quotient.inductionOn q fun t hEq => by
      obtain ⟨_, g, hp, hh⟩ := Quotient.exact hEq
      have hg1 : g = 1 := spinTotal_action_free (g := g) (p := t.1.1.1.2) hp
      subst hg1; simp only [map_one, inv_one, mul_one] at hh
      have hh' : -t.1.2 = t.1.2 := hh
      have h0 := congrArg (t.1.2⁻¹ * ·) hh'
      rw [spin_neg_eq_mul_neg_one, ← mul_assoc, inv_mul_cancel, one_mul] at h0
      exact spin_neg_one_ne_one d h0)
    (fun q => Quotient.inductionOn q fun _ => rfl)
    (fun x => by
      obtain ⟨p, hp⟩ := Quotient.exists_rep (b x)
      obtain ⟨h, hh⟩ := surjective_spinToSO d (M ⟨(x, p), hp⟩)
      exact ⟨Quotient.mk (spinCoverPreSetoid ι b M hM_eq) ⟨(⟨(x, p), hp⟩, h), hh⟩, rfl⟩)
    (fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ hx => by
      have hx' : t₁.1.1.1.1 = t₂.1.1.1.1 := hx
      obtain ⟨g, hg⟩ := Quotient.exact (t₁.1.1.2.trans (hx' ▸ t₂.1.1.2.symm))
      have hg' : g⁻¹ • t₁.1.1.1.2 = t₂.1.1.1.2 := by rw [← hg, inv_smul_smul]
      let h1' : SpinGroup d := t₁.1.2 * (spinEmbed ι g⁻¹)⁻¹
      have hso : spinToSO d h1' = spinToSO d t₂.1.2 := by
        rw [map_mul, map_inv, t₁.2, t₂.2, ← hM_eq t₁.1.1 g⁻¹]; congr 1; exact Subtype.ext (Prod.ext hx' hg')
      rcases (spinToSO_eq_one_iff (h1'⁻¹ * t₂.1.2)).mp (by rw [map_mul, map_inv, hso, inv_mul_cancel]) with hpos | hneg
      · left; exact (Quotient.sound (s := spinCoverPreSetoid ι b M hM_eq)
          ⟨hx', g⁻¹, hg', (by simpa [mul_assoc] using congrArg (h1' * ·) hpos : t₂.1.2 = h1').symm⟩).symm
      · right
        have h2 : t₂.1.2 = -h1' := by rw [spin_neg_eq_mul_neg_one]; simpa [mul_assoc] using congrArg (h1' * ·) hneg
        exact (Quotient.sound (s := spinCoverPreSetoid ι b M hM_eq) (a := spinCoverDeckPre b M t₁) (b := t₂)
          ⟨hx', g⁻¹, hg', (spin_neg_mul _ _).trans h2.symm⟩).symm)
    (spinCoverPre_local ι b M hM_eq)

/-- Quotient constructor for `spinDoubleCoverOfEquivFrame`. -/
def spinDoubleCoverMk (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : ∀ (xp : SpinLiftFiber b) (g : SpinGroup k),
      M ⟨(xp.1.1, g • xp.1.2), (spinPrincipal_mk_smul xp.1.2 g).trans xp.2⟩ =
        M xp * (spinToSO d (spinEmbed ι g))⁻¹)
    (x : X) (p : SpinPrincipal k N m) (hp : Quotient.mk _ p = b x)
    (h : SpinGroup d) (hh : spinToSO d h = M ⟨(x, p), hp⟩) :
    (spinDoubleCoverOfEquivFrame I ι b M hM_eq).Total :=
  Quotient.mk (spinCoverPreSetoid ι b M hM_eq) ⟨(⟨(x, p), hp⟩, h), hh⟩

lemma spinDoubleCoverMk_proj (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : _) (x : X) (p : SpinPrincipal k N m) (hp : _) (h : SpinGroup d) (hh : _) :
    (spinDoubleCoverOfEquivFrame I ι b M hM_eq).proj (spinDoubleCoverMk I ι b M hM_eq x p hp h hh) = x := rfl

lemma spinDoubleCoverMk_deck (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : _) (x : X) (p : SpinPrincipal k N m) (hp : _) (h : SpinGroup d) (hh : _) :
    (spinDoubleCoverOfEquivFrame I ι b M hM_eq).deck (spinDoubleCoverMk I ι b M hM_eq x p hp h hh) =
    spinDoubleCoverMk I ι b M hM_eq x p hp (-h) (by
      rw [spin_neg_eq_mul_neg_one, map_mul, (spinToSO_eq_one_iff (-1 : SpinGroup d)).mpr (Or.inr rfl), mul_one, hh]) := rfl

lemma spinDoubleCoverMk_smul (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : _) (x : X) (p : SpinPrincipal k N m) (hp : _) (h : SpinGroup d) (hh : _) (g : SpinGroup k) :
    spinDoubleCoverMk I ι b M hM_eq x (g • p) ((spinPrincipal_mk_smul p g).trans hp)
      (h * (spinEmbed ι g)⁻¹) (by rw [map_mul, map_inv, hh, hM_eq ⟨(x, p), hp⟩ g]) =
    spinDoubleCoverMk I ι b M hM_eq x p hp h hh := by
  unfold spinDoubleCoverMk; symm
  exact Quotient.sound (s := spinCoverPreSetoid ι b M hM_eq) ⟨rfl, g, rfl, rfl⟩

lemma continuous_spinDoubleCoverMk {Y : Type*} [TopologicalSpace Y]
    (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ)) (hM_eq : _)
    (fx : Y → X) (fp : Y → SpinPrincipal k N m) (fh : Y → SpinGroup d)
    (hfx : Continuous fx) (hfp : Continuous fp) (hfh : Continuous fh)
    (hp : ∀ y, Quotient.mk _ (fp y) = b (fx y)) (hh : ∀ y, spinToSO d (fh y) = M ⟨(fx y, fp y), hp y⟩) :
    Continuous (fun y => spinDoubleCoverMk I ι b M hM_eq (fx y) (fp y) (hp y) (fh y) (hh y)) :=
  continuous_quotient_mk'.comp ((((hfx.prodMk hfp).subtype_mk hp).prodMk hfh).subtype_mk hh)

end EquivFrameCover

/-! ### 3. Lift Projection Helper and 1D Frame Matrix `[t | F]` -/

lemma spinLift_stiefelToGr {k N m : ℕ} {M : Type*} [TopologicalSpace M]
    {g : C(M, Grassmannian k N)}
    (lift : NormalThetaStructure (spinStructure k N m) g)
    {x : M} {p : SpinPrincipal k N m} (hp : Quotient.mk _ p = lift.lift x) :
    stiefelToGr p.frame = g x := by
  have h := lift.map_lift x; rw [← hp] at h; exact h

/-- Index embedding `Fin k ↪ Fin (1 + k)` sending `a ↦ Fin.natAdd 1 a` (shifting by 1). -/
def finNatAdd1Emb (k : ℕ) : Fin k ↪ Fin (1 + k) where
  toFun a := Fin.natAdd 1 a
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

lemma finNatAdd1Emb_apply (k : ℕ) (a : Fin k) : (finNatAdd1Emb k a).1 = 1 + a.1 := rfl

lemma zero_notMem_range_finNatAdd1Emb (k : ℕ) : (0 : Fin (1 + k)) ∉ Set.range (finNatAdd1Emb k) := by
  rintro ⟨a, ha⟩; have := congrArg Fin.val ha; change 1 + a.1 = 0 at this; omega

/-- Square `(1 + k) × (1 + k)` matrix `[t | F]` using `Fin.addCases`. -/
def frameMat1 {k : ℕ} (t : EuclideanSpace ℝ (Fin (1 + k))) (F : Stiefel k (1 + k)) :
    Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ :=
  fun r c => Fin.addCases (motive := fun _ => ℝ) (fun _ => t r) (fun a => F.1 r a) c

@[simp] lemma frameMat1_castAdd {k : ℕ} (t : EuclideanSpace ℝ (Fin (1 + k))) (F : Stiefel k (1 + k))
    (r : Fin (1 + k)) (i : Fin 1) : frameMat1 t F r (Fin.castAdd k i) = t r := Fin.addCases_left i

@[simp] lemma frameMat1_natAdd {k : ℕ} (t : EuclideanSpace ℝ (Fin (1 + k))) (F : Stiefel k (1 + k))
    (r : Fin (1 + k)) (a : Fin k) : frameMat1 t F r (Fin.natAdd 1 a) = F.1 r a := Fin.addCases_right a

lemma frameMat1_orth {k : ℕ} {t : EuclideanSpace ℝ (Fin (1 + k))} {F : Stiefel k (1 + k)}
    (ht : ‖t‖ = 1) (horth : ∀ a : Fin k, ⟪t, stiefelCol F a⟫ = 0) :
    frameMat1 t F ∈ Matrix.orthogonalGroup (Fin (1 + k)) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin (1 + k)) ℝ).mpr <| by
    ext i j; rw [Matrix.mul_apply]
    refine Fin.addCases (fun i0 => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun j0 => ?_) (fun b => ?_) j
    · rw [Subsingleton.elim i0 0, Subsingleton.elim j0 0]
      have h := congrArg (· ^ 2) ht; rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Matrix.transpose_apply, sq] using h
    · rw [Subsingleton.elim i0 0]
      have hb := horth b; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hb
      have hne : Fin.castAdd k (0 : Fin 1) ≠ Fin.natAdd 1 b := fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [Matrix.one_apply_ne hne]
      simpa [stiefelCol, Matrix.transpose_apply, mul_comm] using hb
    · rw [Subsingleton.elim j0 0]
      have ha := horth a; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at ha
      have hne : Fin.natAdd 1 a ≠ Fin.castAdd k (0 : Fin 1) := fun h => by have := congrArg Fin.val h; simp at this
      rw [Matrix.one_apply_ne hne]
      simpa [stiefelCol, Matrix.transpose_apply] using ha
    · have hF := congrFun (congrFun F.2 a) b; rw [Matrix.mul_apply] at hF
      simpa [Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hF

lemma frameMat1_mul_spinEmbed_inv {k : ℕ} (t : EuclideanSpace ℝ (Fin (1 + k)))
    (F : Stiefel k (1 + k)) (g : SpinGroup k) :
    frameMat1 t (((soToOrthogonal k) (spinToSO k g)) • F) =
      frameMat1 t F * (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)⁻¹).1 := by
  have hinv : (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)⁻¹).1 =
      (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)).1ᵀ := by
    rw [map_inv]
    have h1 : (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)).1 *
        (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g))⁻¹.1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)))
    calc (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g))⁻¹.1
        = ((spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)).1ᵀ *
            (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)).1) *
            (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g))⁻¹.1 := by
          rw [(Matrix.mem_orthogonalGroup_iff' _ ℝ).mp (spinToSO (1 + k) _).2.1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [hinv]; ext r c; rw [Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_one]
  have h0 := zero_notMem_range_finNatAdd1Emb k
  have hcast0 : Fin.castAdd k (0 : Fin 1) = (0 : Fin (1 + k)) := rfl
  refine Fin.addCases (fun c0 => ?_) (fun a => ?_) c
  · rw [Subsingleton.elim c0 0]
    have hsum0 : ∑ b : Fin k, frameMat1 t F r (Fin.natAdd 1 b) *
        (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)).1 0 (Fin.natAdd 1 b) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [show Fin.natAdd 1 b = finNatAdd1Emb k b from rfl,
          spinToSO_spinEmbed_apply_notMem_left (finNatAdd1Emb k) g h0 b, mul_zero]
    have h00 : (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)).1 0 0 = 1 := by
      simpa using spinToSO_spinEmbed_apply_notMem_right (finNatAdd1Emb k) g 0 h0
    simp only [Matrix.transpose_apply, hcast0, h00, mul_one, hsum0, add_zero]
    rw [← hcast0, frameMat1_castAdd, frameMat1_castAdd]
  · have hzero : (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)).1 (Fin.natAdd 1 a) 0 = 0 := by
      rw [spinToSO_spinEmbed_apply_notMem_right (finNatAdd1Emb k) g (Fin.natAdd 1 a) h0,
        if_neg (fun h => by have := congrArg Fin.val h; simp at this)]
    simp only [Matrix.transpose_apply, frameMat1_natAdd, hcast0, hzero, mul_zero, zero_add]
    change (F.1 * (spinToSO k g).1ᵀ) r a = ∑ b : Fin k, F.1 r b *
      (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)).1 (Fin.natAdd 1 a) (Fin.natAdd 1 b)
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by
      rw [Matrix.transpose_apply]; exact congrArg (F.1 r b * ·)
        (spinToSO_spinEmbed_apply_mem (finNatAdd1Emb k) g a b).symm

lemma frameMat1_neg_det {k : ℕ} (t : EuclideanSpace ℝ (Fin (1 + k))) (F : Stiefel k (1 + k)) :
    (frameMat1 (-t) F).det = -(frameMat1 t F).det := by
  let D : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ :=
    Matrix.diagonal (Fin.addCases (motive := fun _ => ℝ) (fun _ => -1) (fun _ => 1))
  have h : frameMat1 (-t) F = frameMat1 t F * D := by
    ext r c; rw [Matrix.mul_diagonal]
    refine Fin.addCases (fun c0 => ?_) (fun a => ?_) c
    · rw [Subsingleton.elim c0 0]; simp
    · simp
  rw [h, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_add, Fin.prod_univ_one]
  simp

lemma frameMat1_det_smul {k : ℕ} (t : EuclideanSpace ℝ (Fin (1 + k))) (F : Stiefel k (1 + k)) (g : SpinGroup k) :
    (frameMat1 t (((soToOrthogonal k) (spinToSO k g)) • F)).det = (frameMat1 t F).det := by
  have hdet : (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)⁻¹).1.det = 1 :=
    (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g)⁻¹).2.2
  rw [frameMat1_mul_spinEmbed_inv, Matrix.det_mul, hdet, mul_one]

end SymmetryPhysics.Topology.GeometricBordism.Theta
