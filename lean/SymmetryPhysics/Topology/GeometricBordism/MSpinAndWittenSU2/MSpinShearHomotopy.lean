/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinAmbientAndDoubling
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismReembedAndBowl

/-!
# Geometric Surjectivity, `cycle3SO`, and Linear-Shear Gauss Homotopy for `Spin` Bordism

Supporting geometric lemmas for codimension-1 stabilization of `Spin` bordism:

1. **Open-subset derivative & extended slab compactness (`mfderiv_opensVal'`,
   `bordism_slab_compact_extended`):** manifold derivative of `Subtype.val : U → M` is `id`, and
   collared bordism slabs `[c₁, c₂]` inside `(-δ, L + δ)` are compact.
2. **Codimension-1 surjectivity (`spinDoubleStab_surjective`):** in the stable Whitney range
   `d + 3 ≤ k`, `d + k + 2 ≤ N`, every `Spin(k + 1, N + 1, m)` singular `d`-manifold is bordant
   to a stabilization via `exists_weak_whitney_embedding` + `ThetaBordism.exists_reembed`.
3. **3-cycle alignment (`cycle3SO`, `act_cycle3SO_stabSwapRot_stabilize`,
   `cycle3SO_smul_bordismNormalGaussMap_linear`) and joint linear-shear continuity
   (`continuous_bordismNormalGaussMap_linear`):** aligns sheared `(d + 1)`-bordism embeddings with
   `padGr le_rfl (stabilizeGr (bordismNormalGaussMap E'))` while fixing stabilized boundary lifts.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Topology Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.Tangential
  SymmetryPhysics.Topology.GeometricBordism.PontryaginThom SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
  SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Open-Subset Derivative, Extended Slabs, and Surjectivity -/

section HelpersAndSurjectivity

lemma padStabGr_injective {k N : ℕ} :
    Injective (fun P : Grassmannian k N => padGr le_rfl (stabilizeGr P)) := by
  intro P Q h; apply Subtype.ext; ext i j
  have h1 := congrFun (congrFun (congrArg Subtype.val h) i.castSucc) j.castSucc
  rw [padGr_apply, padGr_apply, dif_pos i.castSucc.2, dif_pos j.castSucc.2, dif_pos i.castSucc.2, dif_pos j.castSucc.2] at h1
  change (stabilizeGr P).1 i.castSucc j.castSucc = (stabilizeGr Q).1 i.castSucc j.castSucc at h1
  simpa [stabilizeGr] using h1

lemma padGr_stabilizeGr_last {k N : ℕ} (P : Grassmannian k N) :
    (padGr le_rfl (stabilizeGr P)).1 (Fin.last N) (Fin.last N) = 1 := by
  rw [padGr_apply, dif_pos (Fin.last N).2, dif_pos (Fin.last N).2]
  have hN : (⟨(Fin.last N).1, (Fin.last N).2⟩ : Fin (N + 1)) = Fin.last N := Fin.ext rfl
  rw [hN]; change Fin.lastCases (motive := fun _ => ℝ) (Fin.lastCases (motive := fun _ => ℝ) 1 (fun _ => 0) (Fin.last N)) _ (Fin.last N) = 1
  rw [Fin.lastCases_last, Fin.lastCases_last]

lemma mfderiv_opensVal' {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ _ := by
  have hmd : MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (I := 𝓡 n) (n := ∞) x).mdifferentiableAt (by simp)
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x.1; have hs : Nonempty U := ⟨x⟩
  have hev : writtenInExtChartAt (𝓡 n) (𝓡 n) x (Subtype.val : U → M) =ᶠ[𝓝[Set.range (𝓡 n)] (extChartAt (𝓡 n) x x)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡 n) x] with y hy
    have hsymm : (((e.subtypeRestr hs).extend (𝓡 n)).symm y : M) = e.symm ((𝓡 n).symm y) :=
      e.subtypeRestr_symm_apply hs hy.2
    have hright : e (e.symm ((𝓡 n).symm y)) = (𝓡 n).symm y := e.right_inv (e.subtypeRestr_target_subset hs hy.2)
    change (𝓡 n) (e (((e.subtypeRestr hs).extend (𝓡 n)).symm y : M)) = y
    rw [hsymm, hright, (𝓡 n).right_inv (extChartAt_target_subset_range x hy)]
  have huniq := (𝓡 n).uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hpt := hev.eq_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x))
  ext v
  change (if MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : U → M) x then
    fderivWithin ℝ (writtenInExtChartAt (𝓡 n) (𝓡 n) x (Subtype.val : U → M)) (Set.range (𝓡 n)) (extChartAt (𝓡 n) x x) else 0) v = v
  rw [if_pos hmd, hev.fderivWithin_eq hpt, fderivWithin_id huniq]; rfl

lemma mfderiv_opens_incl' {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {U V : TopologicalSpace.Opens M} (f : U → V) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hval : (Subtype.val : V → M) ∘ f = (Subtype.val : U → M)) (x : U) :
    mfderiv (𝓡 n) (𝓡 n) f x = ContinuousLinearMap.id ℝ _ := by
  have hc := mfderiv_comp x ((contMDiff_subtype_val (I := 𝓡 n) (n := ∞) (f x)).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
  rw [hval, mfderiv_opensVal' U x, mfderiv_opensVal' V (f x)] at hc
  ext v; exact (DFunLike.congr_fun hc v).symm

lemma bordism_slab_compact_extended {d k N : ℕ} {hN : d + k ≤ N} {hN1 : d + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold d k N hN θ X} (B : ThetaBordism hN1 s t)
    {c₁ c₂ : ℝ} (hc1 : -B.δ < c₁) (hc10 : c₁ ≤ 0) (_hc2L : B.L ≤ c₂) (hc2 : c₂ < B.L + B.δ) :
    IsCompact {z : B.U | c₁ ≤ B.E z (Fin.last (d + k)) ∧ B.E z (Fin.last (d + k)) ≤ c₂} := by
  let τ : B.U → ℝ := fun z => B.E z (Fin.last (d + k))
  have hτ_cont : Continuous τ := (EuclideanSpace.proj (Fin.last (d + k))).continuous.comp B.E_smooth.continuous
  let JL : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩
  let JR : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩
  have hK_L : IsCompact ((fun p : s.M × JL => (B.leftCollar p).1) '' (Set.univ ×ˢ {r : JL | c₁ ≤ r.1 ∧ r.1 ≤ 0})) :=
    (isCompact_univ.prod ((Topology.IsInducing.subtypeVal.isCompact_iff).mpr (by
      convert isCompact_Icc (a := c₁) (b := 0) using 1; ext r; simp only [mem_image, Subtype.exists, mem_Icc]
      exact ⟨fun ⟨q, _, hq, hEq⟩ => hEq ▸ hq, fun hr => ⟨r, ⟨by linarith, by linarith [B.δ_pos]⟩, hr, rfl⟩⟩))).image
      (continuous_subtype_val.comp B.leftCollar.continuous)
  have hK_R : IsCompact ((fun p : t.M × JR => (B.rightCollar p).1) '' (Set.univ ×ˢ {r : JR | B.L ≤ r.1 ∧ r.1 ≤ c₂})) :=
    (isCompact_univ.prod ((Topology.IsInducing.subtypeVal.isCompact_iff).mpr (by
      convert isCompact_Icc (a := B.L) (b := c₂) using 1; ext r; simp only [mem_image, Subtype.exists, mem_Icc]
      exact ⟨fun ⟨q, _, hq, hEq⟩ => hEq ▸ hq, fun hr => ⟨r, ⟨by linarith [B.δ_pos], by linarith⟩, hr, rfl⟩⟩))).image
      (continuous_subtype_val.comp B.rightCollar.continuous)
  refine ((B.slab_compact.union hK_L).union hK_R).of_isClosed_subset
    ((isClosed_le continuous_const hτ_cont).inter (isClosed_le hτ_cont continuous_const)) fun z ⟨hz1, hz2⟩ => ?_
  by_cases h0 : 0 ≤ B.E z (Fin.last (d + k))
  · by_cases hL : B.E z (Fin.last (d + k)) ≤ B.L
    · exact Or.inl (Or.inl ⟨h0, hL⟩)
    · have hgt : B.L - B.δ < B.E z (Fin.last (d + k)) := by linarith [B.δ_pos]
      refine Or.inr ⟨B.rightCollar.symm ⟨z, hgt⟩, ⟨Set.mem_univ _, ?_⟩,
        congrArg Subtype.val (B.rightCollar.apply_symm_apply _)⟩
      have hEq : (B.rightCollar.symm ⟨z, hgt⟩).2.1 = B.E z (Fin.last (d + k)) := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k + 1)) => v (Fin.last (d + k)))
          (B.rightCollar_E (B.rightCollar.symm ⟨z, hgt⟩).1 (B.rightCollar.symm ⟨z, hgt⟩).2)
        rw [congrArg Subtype.val (B.rightCollar.apply_symm_apply _), snocVec_last] at this; exact this.symm
      change B.L ≤ (B.rightCollar.symm ⟨z, hgt⟩).2.1 ∧ (B.rightCollar.symm ⟨z, hgt⟩).2.1 ≤ c₂
      rw [hEq]; exact ⟨le_of_not_ge hL, hz2⟩
  · have hlt : B.E z (Fin.last (d + k)) < B.δ := by linarith [B.δ_pos]
    refine Or.inl (Or.inr ⟨B.leftCollar.symm ⟨z, hlt⟩, ⟨Set.mem_univ _, ?_⟩,
      congrArg Subtype.val (B.leftCollar.apply_symm_apply _)⟩)
    have hEq : (B.leftCollar.symm ⟨z, hlt⟩).2.1 = B.E z (Fin.last (d + k)) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k + 1)) => v (Fin.last (d + k)))
        (B.leftCollar_E (B.leftCollar.symm ⟨z, hlt⟩).1 (B.leftCollar.symm ⟨z, hlt⟩).2)
      rw [congrArg Subtype.val (B.leftCollar.apply_symm_apply _), snocVec_last] at this; exact this.symm
    change c₁ ≤ (B.leftCollar.symm ⟨z, hlt⟩).2.1 ∧ (B.leftCollar.symm ⟨z, hlt⟩).2.1 ≤ 0
    rw [hEq]; exact ⟨hz1, le_of_not_ge h0⟩

/-- Surjectivity of `thetaStabilizeHom` along `spinDoubleStabHom` for `d + 3 ≤ k`, `d + k + 2 ≤ N`. -/
theorem spinDoubleStab_surjective {d k N m : ℕ} (h2 : 2 ≤ d + k) (hN2 : d + k + 2 ≤ N)
    (hk : d + 3 ≤ k) (X : Type*) [TopologicalSpace X] :
    Surjective (thetaStabilizeHom h2 hN2 le_rfl X (spinDoubleStabHom k N m)) := by
  intro b; refine Quotient.inductionOn b fun t => ?_
  obtain ⟨e₀, he₀_sm, he₀_inj, he₀_imm⟩ := exists_weak_whitney_embedding (M := t.M) (by omega : 2 * d + 1 ≤ d + k)
  let e' : t.M → EuclideanSpace ℝ (Fin (d + (k + 1))) := padVec (Nat.le_succ (d + k)) ∘ e₀
  have he'_sm : ContMDiff (𝓡 d) (𝓡 (d + (k + 1))) ∞ e' := (padVec (Nat.le_succ (d + k))).contMDiff.comp he₀_sm
  have he'_inj : Injective e' := (padVec_injective (Nat.le_succ (d + k))).comp he₀_inj
  have he'_imm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + (k + 1))) e' x) := fun x v₁ v₂ hv =>
    he₀_imm x (padVec_injective (Nat.le_succ (d + k)) <| (mfderiv_padVec_succ_comp he₀_sm x v₁).symm.trans
      ((congrArg (fun v : TangentSpace (𝓡 (d + (k + 1))) _ => (v : EuclideanSpace ℝ (Fin (d + (k + 1))))) hv).trans
        (mfderiv_padVec_succ_comp he₀_sm x v₂)))
  obtain ⟨lift', ⟨Bre⟩⟩ := ThetaBordism.exists_reembed (by omega : d + 1 < k + 1) (by omega : d + (k + 1) + 1 ≤ N + 1)
    t e' he'_sm he'_inj he'_imm
  let R := stabSwapRot (by omega : d + k ≤ N) le_rfl
  let eD := (spinDoubleStabHom_isClosedEmbedding k N m).isEmbedding.toHomeomorph
  have hmap_inv : ∀ x : t.M, (spinStructure (k + 1) (N + 1) m).map (SOEquivariantStructure.act R⁻¹ (lift'.lift x)) =
      padGr le_rfl (stabilizeGr (normalGaussMap d e₀ he₀_imm (by omega) x)) := fun x => by
    rw [SOEquivariantStructure.map_act, lift'.map_lift x]
    have hst : R • padGr le_rfl (stabilizeGr (normalGaussMap d e₀ he₀_imm (by omega : d + k ≤ N) x)) =
        normalGaussMap d e' he'_imm (by omega : d + (k + 1) ≤ N + 1) x :=
      stabSwapRot_smul_normalGaussMap (by omega : d + k ≤ N) le_rfl he₀_sm he₀_imm he'_imm x
    change R⁻¹ • normalGaussMap d e' he'_imm (by omega : d + (k + 1) ≤ N + 1) x = _
    rw [← hst, inv_smul_smul]
  have hmem : ∀ x : t.M, SOEquivariantStructure.act R⁻¹ (lift'.lift x) ∈ Set.range (spinDoubleStabHom k N m).toFun :=
    fun x => (mem_range_spinDoubleStabHom_iff (by omega) _).mpr <| by
      rw [hmap_inv x]; exact padGr_stabilizeGr_last _
  let s₀ : ThetaSingularManifold d k N (by omega) (spinStructure k N (2 * m + 1)) X :=
    { M := t.M, e := e₀, e_smooth := he₀_sm, e_inj := he₀_inj, e_imm := he₀_imm, f := t.f
      lift := ⟨⟨fun x => eD.symm ⟨SOEquivariantStructure.act R⁻¹ (lift'.lift x), hmem x⟩,
          eD.symm.continuous.comp (Continuous.subtype_mk ((SOEquivariantStructure.continuous_act).comp
            (continuous_const.prodMk lift'.lift.continuous)) _)⟩,
        fun x => padStabGr_injective <| ((spinDoubleStabHom k N m).map_comp _).symm.trans <|
          (congrArg (spinStructure (k + 1) (N + 1) m).map (congrArg Subtype.val (eD.apply_symm_apply _))).trans
            (hmap_inv x)⟩ }
  refine ⟨ThetaBordismGroup.mk s₀, ?_⟩
  rw [thetaStabilizeHom_mk]
  have hB0 : ThetaBordism (by omega : d + (k + 1) + 1 ≤ N + 1) (thetaStabilize (spinDoubleStabHom k N m) s₀)
      { t with e := e', e_smooth := he'_sm, e_inj := he'_inj, e_imm := he'_imm, lift := lift' } :=
    ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 d) t.M ∞) (fun _ => rfl) (fun _ => rfl) fun x => by
      change lift'.lift x = SOEquivariantStructure.act R ((spinDoubleStabHom k N m).toFun (eD.symm ⟨SOEquivariantStructure.act R⁻¹ (lift'.lift x), hmem x⟩))
      rw [show (spinDoubleStabHom k N m).toFun (eD.symm ⟨SOEquivariantStructure.act R⁻¹ (lift'.lift x), hmem x⟩) =
          SOEquivariantStructure.act R⁻¹ (lift'.lift x) from congrArg Subtype.val (eD.apply_symm_apply _),
        ← SOEquivariantStructure.mul_act, mul_inv_cancel, SOEquivariantStructure.one_act]
  exact ThetaBordismGroup.sound ⟨hB0.trans (Bre.symm (by omega))⟩

end HelpersAndSurjectivity

/-! ### 2. 3-Cycle Alignment `cycle3SO` and Joint Linear-Shear Continuity -/

section Cycle3AndShearGauss

/-- Even 3-cycle in `SO(N + 1)` cycling `e_p ↦ e_N ↦ e_{p+1} ↦ e_p` (`p + 1 < N`). -/
def cycle3SO {p N : ℕ} (hp : p + 1 < N) : Matrix.specialOrthogonalGroup (Fin (N + 1)) ℝ :=
  planarRot (⟨p + 1, by omega⟩ : Fin (N + 1)) (Fin.last N)
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (-(Real.pi / 2)) *
  planarRot (⟨p, by omega⟩ : Fin (N + 1)) (⟨p + 1, by omega⟩ : Fin (N + 1))
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (-(Real.pi / 2))

lemma cycle3SO_mulVec {p N : ℕ} (hp : p + 1 < N) (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ((cycle3SO hp).1 *ᵥ v) i =
      if i.1 = p then v ⟨p + 1, by omega⟩
      else if i.1 = p + 1 then v (Fin.last N)
      else if i.1 = N then v ⟨p, by omega⟩
      else v i := by
  let i0 : Fin (N + 1) := ⟨p, by omega⟩
  let i1 : Fin (N + 1) := ⟨p + 1, by omega⟩
  let i2 : Fin (N + 1) := Fin.last N
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  let vE : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 v
  let uE : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 (planarRotMat i0 i1 (-(Real.pi / 2)) *ᵥ vE)
  change ((planarRotMat i1 i2 (-(Real.pi / 2)) * planarRotMat i0 i1 (-(Real.pi / 2))) *ᵥ vE) i = _
  rw [← Matrix.mulVec_mulVec]
  change (planarRotMat i1 i2 (-(Real.pi / 2)) *ᵥ uE) i = _
  rw [planarRotMat_mulVec _ _ h12, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  have hR1 : ∀ a : Fin (N + 1), uE a = if a = i0 then v i1 else if a = i1 then -(v i0) else v a := fun a => by
    change (planarRotMat i0 i1 (-(Real.pi / 2)) *ᵥ vE) a = _
    rw [planarRotMat_mulVec _ _ h01, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    split_ifs <;> simp [vE]
  by_cases hi0 : i.1 = p
  · have hi0' : i = i0 := Fin.ext hi0
    have hni1 : i ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
    have hni2 : i ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i2] at this; omega
    rw [if_pos hi0, if_neg hni1, if_neg hni2, hR1, if_pos hi0']
  · by_cases hi1 : i.1 = p + 1
    · have hi1' : i = i1 := Fin.ext hi1
      have hni0 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      rw [if_neg hi0, if_pos hi1, if_pos hi1', hR1 i2, if_neg hni0, if_neg h12.symm]; ring
    · by_cases hi2 : i.1 = N
      · have hi2' : i = i2 := Fin.ext hi2; subst hi2'
        rw [if_neg hi0, if_neg hi1, if_pos hi2, if_neg h12.symm, if_pos rfl, hR1 i1, if_neg h01.symm, if_pos rfl]; ring
      · have hni0 : i ≠ i0 := fun h => hi0 (congrArg Fin.val h)
        have hni1 : i ≠ i1 := fun h => hi1 (congrArg Fin.val h)
        have hni2 : i ≠ i2 := fun h => hi2 (congrArg Fin.val h)
        rw [if_neg hi0, if_neg hi1, if_neg hi2, if_neg hni1, if_neg hni2, hR1, if_neg hni0, if_neg hni1]

lemma act_cycle3SO_stabSwapRot_stabilize {d k N m : ℕ} (hN2 : d + k + 2 ≤ N)
    (b : (spinStructure k N (2 * m + 1)).B)
    (hsupp : ∀ i : Fin N, d + k ≤ i.1 → ((spinStructure k N (2 * m + 1)).map b).1 i i = 0) :
    SOEquivariantStructure.act (cycle3SO (by omega : d + k + 1 < N))
      (SOEquivariantStructure.act (stabSwapRot (by omega : d + k ≤ N) le_rfl)
        ((spinDoubleStabHom k N m).toFun b)) = (spinDoubleStabHom k N m).toFun b := by
  induction b using Quotient.inductionOn' with | h p =>
  have hrow0 : ∀ i : Fin N, d + k ≤ i.1 → ∀ a : Fin k, p.frame.1 i a = 0 := fun i hi a => by
    have hsum : ∑ c : Fin k, p.frame.1 i c * p.frame.1 i c = 0 := hsupp i hi
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp hsum a (Finset.mem_univ a))
  rw [← SOEquivariantStructure.mul_act]
  refine congrArg (Quotient.mk _) (principalTotalEquivProd.injective (Prod.ext (Subtype.ext ?_) rfl))
  ext i a
  change (((cycle3SO (by omega : d + k + 1 < N)).1 * (stabSwapRot (by omega : d + k ≤ N) le_rfl).1) *
      (stabilizeStiefel le_rfl p.frame).1) i a = (stabilizeStiefel le_rfl p.frame).1 i a
  let v : EuclideanSpace ℝ (Fin (N + 1)) := (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun j => (stabilizeStiefel le_rfl p.frame).1 j a
  have h1 : (((cycle3SO (by omega : d + k + 1 < N)).1 * (stabSwapRot (by omega : d + k ≤ N) le_rfl).1) *
      (stabilizeStiefel le_rfl p.frame).1) i a =
      ((cycle3SO (by omega : d + k + 1 < N)).1 *ᵥ ((stabSwapRot (by omega : d + k ≤ N) le_rfl).1 *ᵥ v)) i := by
    rw [Matrix.mulVec_mulVec]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
  rw [h1, cycle3SO_mulVec (by omega : d + k + 1 < N)]
  have hv_dk : v ⟨d + k, by omega⟩ = 0 := by
    dsimp only [v]; change (stabilizeStiefel le_rfl p.frame).1 ⟨d + k, by omega⟩ a = 0
    refine Fin.lastCases (by rw [stabilizeStiefel_apply_last, if_neg (by dsimp; omega)]) (fun a' => ?_) a
    rw [stabilizeStiefel_apply_castSucc, dif_pos (by dsimp; omega)]; exact hrow0 ⟨d + k, by omega⟩ le_rfl a'
  have hv_dk1 : v ⟨d + k + 1, by omega⟩ = 0 := by
    dsimp only [v]; change (stabilizeStiefel le_rfl p.frame).1 ⟨d + k + 1, by omega⟩ a = 0
    refine Fin.lastCases (by rw [stabilizeStiefel_apply_last, if_neg (by dsimp; omega)]) (fun a' => ?_) a
    rw [stabilizeStiefel_apply_castSucc, dif_pos (by dsimp; omega)]; exact hrow0 ⟨d + k + 1, by omega⟩ (by dsimp; omega) a'
  have hsw : ∀ j : Fin (N + 1), ((stabSwapRot (by omega : d + k ≤ N) le_rfl).1 *ᵥ v) j =
      if j.1 = d + k then v (Fin.last N)
      else if j.1 = N then -(v ⟨d + k, by omega⟩)
      else v j := fun j => by
    rw [stabSwapRot_mulVec (by omega : d + k ≤ N) le_rfl, dif_pos (by omega : d + k < N)]; rfl
  simp only [hsw]
  by_cases hi1 : i.1 = d + k
  · rw [if_pos hi1, if_neg (by omega), if_neg (by omega), hv_dk1]
    have : i = ⟨d + k, by omega⟩ := Fin.ext hi1; rw [this]; exact hv_dk.symm
  · by_cases hi2 : i.1 = d + k + 1
    · rw [if_neg hi1, if_pos hi2, if_neg (by simp; omega), if_pos (by simp), hv_dk, neg_zero]
      have : i = ⟨d + k + 1, by omega⟩ := Fin.ext hi2; rw [this]; exact hv_dk1.symm
    · by_cases hi3 : i.1 = N
      · rw [if_neg hi1, if_neg hi2, if_pos hi3, if_pos (by simp)]
        have : i = Fin.last N := Fin.ext hi3; rw [this]; rfl
      · rw [if_neg hi1, if_neg hi2, if_neg hi3, if_neg hi1, if_neg hi3]; rfl

lemma continuous_bordismNormalGaussMap_linear {d k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) U] [IsManifold (𝓡 (d + 1)) ∞ U]
    {E : U → EuclideanSpace ℝ (Fin (d + k + 1))} (hE : ContMDiff (𝓡 (d + 1)) (𝓡 (d + k + 1)) ∞ E)
    (L : unitInterval → EuclideanSpace ℝ (Fin (d + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + k + 1)))
    (hL : Continuous L) (himm : ∀ r z, Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) (fun w => L r (E w)) z))
    (hN1 : d + k + 1 ≤ N) :
    Continuous (fun p : unitInterval × U =>
      bordismNormalGaussMap d (k := k) (fun w => L p.1 (E w)) (himm p.1) hN1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun _ =>
    (EuclideanSpace.proj i).continuous.comp ((padVec hN1).continuous.comp ?_)) _
  have hP : Continuous (fun p : unitInterval × U => normalProj (d + 1) (fun w => L p.1 (E w)) p.2) := by
    rw [continuous_iff_continuousAt]; rintro ⟨r₀, z₀⟩
    let c := chartAt (EuclideanSpace ℝ (Fin (d + 1))) z₀
    have hz₀ : z₀ ∈ c.source := mem_chart_source _ z₀
    have hloc : ContDiffOn ℝ ∞ (E ∘ c.symm) c.target :=
      contMDiffOn_iff_contDiffOn.mp (hE.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (E := EuclideanSpace ℝ (Fin (d + 1))) z₀)))
    let J0 := fderiv ℝ (E ∘ c.symm)
    have hJ0_cont : ContinuousOn J0 c.target := (hloc.fderiv_of_isOpen (m := ∞) c.open_target (by simp)).continuousOn
    let J : unitInterval × U → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + k + 1))) :=
      fun p => (L p.1).comp (J0 (c p.2))
    have hc_at : ContinuousAt (fun p : unitInterval × U => c p.2) (r₀, z₀) :=
      ContinuousAt.comp (c.continuousOn.continuousAt (c.open_source.mem_nhds hz₀))
        (continuousAt_snd : ContinuousAt (fun p : unitInterval × U => p.2) (r₀, z₀))
    have hJ0c_at : ContinuousAt (fun p : unitInterval × U => J0 (c p.2)) (r₀, z₀) :=
      ContinuousAt.comp (f := fun p : unitInterval × U => c p.2) (g := J0)
        (hJ0_cont.continuousAt (c.open_target.mem_nhds (c.map_source hz₀))) hc_at
    have hJ_at : ContinuousAt J (r₀, z₀) := (hL.continuousAt.comp continuousAt_fst).clm_comp hJ0c_at
    let adjCLM : (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + k + 1))) →L[ℝ]
        (EuclideanSpace ℝ (Fin (d + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    have hJadj_at : ContinuousAt (fun p => (J p).adjoint) (r₀, z₀) := adjCLM.continuous.continuousAt.comp hJ_at
    have hJ_range : ∀ (r : unitInterval) (z : U), z ∈ c.source →
        LinearMap.range (J (r, z)).toLinearMap = tangentSubspace (d + 1) (fun w => L r (E w)) z ∧
        Injective (J (r, z)) := fun r z hz => by
      have hu := c.map_source hz; have hcz := c.left_inv hz
      have hmd_s : MDifferentiableAt (𝓡 (d + 1)) (𝓡 (d + 1)) c.symm (c z) :=
        ((contMDiffOn_symm_of_mem_maximalAtlas (E := EuclideanSpace ℝ (Fin (d + 1))) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas (E := EuclideanSpace ℝ (Fin (d + 1))) z₀)).contMDiffAt
          (c.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
      have hmd_c : MDifferentiableAt (𝓡 (d + 1)) (𝓡 (d + 1)) c (c.symm (c z)) :=
        ((contMDiffOn_of_mem_maximalAtlas (E := EuclideanSpace ℝ (Fin (d + 1))) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas (E := EuclideanSpace ℝ (Fin (d + 1))) z₀)).contMDiffAt
          (c.open_source.mem_nhds (c.map_target hu))).mdifferentiableAt (by simp)
      have hcomp_id := mfderiv_comp (c z) hmd_c hmd_s
      have hev_id : (c ∘ c.symm) =ᶠ[𝓝 (c z)] id :=
        Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hu) fun _ hw => c.right_inv hw
      rw [hev_id.mfderiv_eq, mfderiv_id] at hcomp_id
      have hcs_inj : Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) c.symm (c z)) := fun v₁ v₂ hv => by
        have h1 := DFunLike.congr_fun hcomp_id v₁; have h2 := DFunLike.congr_fun hcomp_id v₂
        simp only [ContinuousLinearMap.comp_apply] at h1 h2; change v₁ = _ at h1; change v₂ = _ at h2; rw [h1, h2, hv]
      have _ : FiniteDimensional ℝ (TangentSpace (𝓡 (d + 1)) (c z)) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (d + 1))))
      have _ : FiniteDimensional ℝ (TangentSpace (𝓡 (d + 1)) (c.symm (c z))) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (d + 1))))
      have hcs_bij : Bijective (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) c.symm (c z)) :=
        ⟨hcs_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hcs_inj⟩
      have hLcomp : ∀ (w : U) (v : TangentSpace (𝓡 (d + 1)) w),
          mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) (fun u => L r (E u)) w v =
            L r (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) E w v) := fun w v =>
        DFunLike.congr_fun (((L r).hasFDerivAt.hasMFDerivAt.comp w ((hE w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv) v
      have hJa : ∀ v, J (r, z) v = mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) (fun u => L r (E u)) (c.symm (c z))
          (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) c.symm (c z) v) := fun v => by
        have hc0 := mfderiv_comp (c z) ((hE (c.symm (c z))).mdifferentiableAt (by simp)) hmd_s
        rw [mfderiv_eq_fderiv] at hc0
        change L r (fderiv ℝ (E ∘ c.symm) (c z) v) = _
        exact (congrArg (L r) (DFunLike.congr_fun hc0 v)).trans (hLcomp _ _).symm
      refine ⟨?_, fun v₁ v₂ hv => by rw [hJa v₁, hJa v₂] at hv; exact hcs_inj (himm r (c.symm (c z)) hv)⟩
      ext y; simp only [tangentSubspace, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      constructor
      · rintro ⟨v, rfl⟩; rw [hJa v]
        have hsub : ∀ {z₁ : U}, z₁ = z → ∀ w : EuclideanSpace ℝ (Fin (d + 1)),
            ∃ v', mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) (fun u => L r (E u)) z v' =
              mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) (fun u => L r (E u)) z₁ w := by rintro _ rfl w; exact ⟨w, rfl⟩
        exact hsub hcz _
      · rintro ⟨v, rfl⟩
        have hsub : ∀ {z₁ : U}, z₁ = z → ∃ w, mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) (fun u => L r (E u)) z₁ w =
            mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) (fun u => L r (E u)) z v := by rintro _ rfl; exact ⟨v, rfl⟩
        obtain ⟨w, hw⟩ := hsub hcz; obtain ⟨u', hu'⟩ := hcs_bij.2 w
        exact ⟨u', by rw [hJa u', hu', hw]; rfl⟩
    have hG_at : ContinuousAt (fun p => (J p).adjoint.comp (J p)) (r₀, z₀) := hJadj_at.clm_comp hJ_at
    have hinv_at : ContinuousAt (fun p => Ring.inverse ((J p).adjoint.comp (J p))) (r₀, z₀) := by
      let u0 := unitOfBijective ((J (r₀, z₀)).adjoint.comp (J (r₀, z₀))) (gram_bijective (J (r₀, z₀)) (hJ_range r₀ z₀ hz₀).2)
      have hu : (u0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) =
          (J (r₀, z₀)).adjoint.comp (J (r₀, z₀)) := rfl
      have hri : ContinuousAt (Ring.inverse : (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) → _)
          ((J (r₀, z₀)).adjoint.comp (J (r₀, z₀))) := by
        rw [← hu]; exact (contDiffAt_ringInverse ℝ (n := ∞) u0).continuousAt
      exact ContinuousAt.comp (f := fun p : unitInterval × U => (J p).adjoint.comp (J p)) hri hG_at
    have hPloc_at : ContinuousAt (fun p => ContinuousLinearMap.id ℝ _ -
        (J p).comp ((Ring.inverse ((J p).adjoint.comp (J p))).comp (J p).adjoint)) (r₀, z₀) :=
      continuousAt_const.sub (hJ_at.clm_comp (hinv_at.clm_comp hJadj_at))
    refine hPloc_at.congr ?_
    filter_upwards [(c.open_source.preimage continuous_snd).mem_nhds hz₀] with ⟨r, z⟩ hz
    rw [normalProj_eq_id_sub, ← (hJ_range r z hz).1, starProjection_range_eq_gram (J (r, z)) (hJ_range r z hz).2]
  exact hP.clm_apply continuous_const

/-- If `cycle3SO *ᵥ padVec E₁ = padVec E'` on `U`, then `cycle3SO` rotates `bordismNormalGaussMap E₁`
onto `padGr le_rfl (stabilizeGr (bordismNormalGaussMap E'))`. -/
lemma cycle3SO_smul_bordismNormalGaussMap_linear {d k N : ℕ} (hN2 : d + k + 2 ≤ N)
    {U : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) U]
    [IsManifold (𝓡 (d + 1)) ∞ U]
    {E₁ : U → EuclideanSpace ℝ (Fin (d + (k + 1) + 1))} (hE₁_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) ∞ E₁)
    (hE₁_imm : ∀ z, Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) E₁ z))
    {E' : U → EuclideanSpace ℝ (Fin (d + k + 1))} (hE'_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + k + 1)) ∞ E')
    (hE'_imm : ∀ z, Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) E' z))
    (halign : ∀ w : U, (cycle3SO (by omega : d + k + 1 < N)).1 *ᵥ padVec (by omega : d + (k + 1) + 1 ≤ N + 1) (E₁ w) =
      (padVec (by omega : d + k + 1 ≤ N + 1) (E' w) : Fin (N + 1) → ℝ)) (z : U) :
    cycle3SO (by omega : d + k + 1 < N) • bordismNormalGaussMap d (k := k + 1) E₁ hE₁_imm (by omega : d + (k + 1) + 1 ≤ N + 1) z =
      padGr le_rfl (stabilizeGr (bordismNormalGaussMap d (k := k) E' hE'_imm (by omega : d + k + 1 ≤ N) z)) := by
  let C3 := cycle3SO (by omega : d + k + 1 < N)
  let Q := C3 • bordismNormalGaussMap d (k := k + 1) E₁ hE₁_imm (by omega : d + (k + 1) + 1 ≤ N + 1) z
  let R := padGr le_rfl (stabilizeGr (bordismNormalGaussMap d (k := k) E' hE'_imm (by omega : d + k + 1 ≤ N) z))
  have hQ_fix : ∀ v : EuclideanSpace ℝ (Fin (N + 1)), R.1 *ᵥ v = (v : Fin (N + 1) → ℝ) → Q.1 *ᵥ v = (v : Fin (N + 1) → ℝ) := by
    intro v hv
    have hC3inv : (bordismNormalGaussMap d (k := k + 1) E₁ hE₁_imm (by omega : d + (k + 1) + 1 ≤ N + 1) z).1 *ᵥ (C3.1ᵀ *ᵥ v) = C3.1ᵀ *ᵥ v := by
      let w : EuclideanSpace ℝ (Fin (N + 1)) := (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (C3.1ᵀ *ᵥ v)
      change (bordismNormalGaussMap d (k := k + 1) E₁ hE₁_imm (by omega) z).1 *ᵥ w = (w : Fin (N + 1) → ℝ)
      have hv_lt : ∀ i : Fin (N + 1), d + k + 1 ≤ i.1 → i.1 < N → v i = 0 := fun i hi1 hi2 => by
        have := congrFun hv i; rw [← this]
        have hRi : ∀ j : Fin (N + 1), R.1 i j = 0 := fun j => by
          rw [padGr_apply, dif_pos i.2, dif_pos j.2]
          change (stabilizeGr (bordismNormalGaussMap d (k := k) E' hE'_imm (by omega) z)).1 i j = 0
          have hi_eq : i = (⟨i.1, hi2⟩ : Fin N).castSucc := Fin.ext rfl
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [stabilizeGr, Fin.lastCases_last]; rw [hi_eq]; exact Fin.lastCases_castSucc _
          · simp only [stabilizeGr, Fin.lastCases_castSucc]; rw [hi_eq, Fin.lastCases_castSucc]
            exact padVec_apply_ge (by omega : d + k + 1 ≤ N) _ hi1
        simp [Matrix.mulVec, dotProduct, hRi]
      have hw_ge : ∀ i : Fin (N + 1), d + (k + 1) + 1 ≤ i.1 → w i = 0 := fun i hi => by
        have hC3w : C3.1 *ᵥ w = (v : Fin (N + 1) → ℝ) := by
          change C3.1 *ᵥ (C3.1ᵀ *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin (N + 1)) ℝ).mp C3.2.1, Matrix.one_mulVec]
        by_cases hiN : i.1 = N
        · have h1 := congrFun hC3w ⟨d + k + 1, by omega⟩
          rw [cycle3SO_mulVec (by omega : d + k + 1 < N), if_neg (by dsimp; omega), if_pos rfl] at h1
          have : i = Fin.last N := Fin.ext hiN; rw [this, h1]; exact hv_lt ⟨d + k + 1, by omega⟩ le_rfl (by dsimp; omega)
        · have hci := congrFun hC3w i
          rw [cycle3SO_mulVec (by omega : d + k + 1 < N), if_neg (by omega), if_neg (by omega), if_neg hiN] at hci
          have hi_lt : i.1 < N := by have := i.2; omega
          rw [hci]; exact hv_lt i (by omega) hi_lt
      have hproj_v : projVec (by omega : d + k + 1 ≤ N + 1) v ∈ normalSubspace (d + 1) E' z := by
        have hmatch : normalProj (d + 1) E' z (projVec (by omega : d + k + 1 ≤ N + 1) v) =
            projVec (by omega : d + k + 1 ≤ N + 1) v := PiLp.ext fun a => by
          have ha := congrFun hv ⟨a.1, by omega⟩
          have hRmul : (R.1 *ᵥ v) ⟨a.1, by omega⟩ = (normalProj (d + 1) E' z (projVec (by omega : d + k + 1 ≤ N + 1) v)) a := by
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
            have ha_eq : (⟨a.1, by omega⟩ : Fin (N + 1)) = (⟨a.1, by omega⟩ : Fin N).castSucc := Fin.ext rfl
            have hlast : R.1 ⟨a.1, by omega⟩ (Fin.last N) = 0 := by
              rw [padGr_apply, dif_pos (by omega : a.1 < N + 1), dif_pos (Fin.last N).2]
              change (stabilizeGr _).1 ⟨a.1, by omega⟩ (Fin.last N) = 0
              simp only [stabilizeGr, Fin.lastCases_last]; rw [ha_eq]; exact Fin.lastCases_castSucc _
            rw [hlast, zero_mul, add_zero]
            have hmulN := congrFun (bordismNormalProjMatrix_mulVec d E' (by omega : d + k + 1 ≤ N) z (projVec (Nat.le_succ N) v)) ⟨a.1, by omega⟩
            change (bordismNormalProjMatrix d E' (by omega : d + k + 1 ≤ N) z *ᵥ projVec (Nat.le_succ N) v) ⟨a.1, by omega⟩ =
              (padVec (by omega : d + k + 1 ≤ N) (normalProj (d + 1) E' z (projVec (by omega : d + k + 1 ≤ N) (projVec (Nat.le_succ N) v)))) ⟨a.1, by omega⟩ at hmulN
            rw [padVec_apply_lt (by omega : d + k + 1 ≤ N) _ (show (⟨a.1, by omega⟩ : Fin N).1 < d + k + 1 from a.2)] at hmulN
            rw [show projVec (by omega : d + k + 1 ≤ N) (projVec (Nat.le_succ N) v) = projVec (by omega : d + k + 1 ≤ N + 1) v from rfl] at hmulN
            rw [← hmulN, Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun j _ => by
              rw [padGr_apply, dif_pos (by omega : a.1 < N + 1), dif_pos j.castSucc.2]
              change (stabilizeGr _).1 ⟨a.1, by omega⟩ j.castSucc * _ = _
              simp only [stabilizeGr, Fin.lastCases_castSucc]; rw [ha_eq, Fin.lastCases_castSucc]; rfl
          rw [← hRmul]; exact ha
        rw [← hmatch]; exact normalProj_mem E' z _
      have hw_norm : projVec (by omega : d + (k + 1) + 1 ≤ N + 1) w ∈ normalSubspace (d + 1) E₁ z := by
        rintro u0 ⟨t, rfl⟩
        let tv₁ : EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) := mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) E₁ z t
        let tv₂ : EuclideanSpace ℝ (Fin (d + k + 1)) := mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) E' z t
        have hC3_tan : C3.1 *ᵥ padVec (by omega : d + (k + 1) + 1 ≤ N + 1) tv₁ =
            (padVec (by omega : d + k + 1 ≤ N + 1) tv₂ : Fin (N + 1) → ℝ) := by
          let fC : EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
            (matToCLM C3.1).comp (padVec (by omega : d + (k + 1) + 1 ≤ N + 1))
          have h1 := (fC.hasFDerivAt.hasMFDerivAt.comp z ((hE₁_sm z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
          have h2 := ((padVec (by omega : d + k + 1 ≤ N + 1)).hasFDerivAt.hasMFDerivAt.comp z ((hE'_sm z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
          have heq : fC ∘ E₁ = padVec (by omega : d + k + 1 ≤ N + 1) ∘ E' := funext fun y => PiLp.ext fun i => congrFun (halign y) i
          rw [heq] at h1
          have ht := congrArg (fun L => (L t : EuclideanSpace ℝ (Fin (N + 1)))) (h1.symm.trans h2)
          exact funext fun i => congrArg (fun x : EuclideanSpace ℝ (Fin (N + 1)) => x i) ht
        have hinner : ⟪tv₁, projVec (by omega : d + (k + 1) + 1 ≤ N + 1) w⟫ =
            ⟪tv₂, projVec (by omega : d + k + 1 ≤ N + 1) v⟫ := by
          rw [← inner_padVec_left, ← inner_padVec_left]
          calc ⟪padVec (by omega : d + (k + 1) + 1 ≤ N + 1) tv₁, w⟫
              = ⟪(WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (C3.1 *ᵥ padVec (by omega) tv₁), v⟫ := by
                change ∑ r : Fin (N + 1), (C3.1ᵀ *ᵥ v) r * (padVec (by omega : d + (k + 1) + 1 ≤ N + 1) tv₁) r =
                  ∑ s : Fin (N + 1), v s * (C3.1 *ᵥ padVec (by omega : d + (k + 1) + 1 ≤ N + 1) tv₁) s
                simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                  rw [Matrix.transpose_apply]; ring
            _ = ⟪padVec (by omega : d + k + 1 ≤ N + 1) tv₂, v⟫ := by
                rw [show (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (C3.1 *ᵥ padVec (by omega) tv₁) =
                  padVec (by omega : d + k + 1 ≤ N + 1) tv₂ from PiLp.ext fun i => congrFun hC3_tan i]
        change ⟪tv₁, projVec (by omega : d + (k + 1) + 1 ≤ N + 1) w⟫ = 0
        rw [hinner]; exact hproj_v tv₂ ⟨t, rfl⟩
      change bordismNormalProjMatrix d E₁ (by omega : d + (k + 1) + 1 ≤ N + 1) z *ᵥ w = w
      rw [bordismNormalProjMatrix_mulVec]
      change (padVec (by omega : d + (k + 1) + 1 ≤ N + 1) (normalProj (d + 1) E₁ z (projVec (by omega : d + (k + 1) + 1 ≤ N + 1) w)) : Fin (N + 1) → ℝ) = w
      rw [normalProj_eq_self hw_norm]
      exact funext fun i => by
        by_cases hi : i.1 < d + (k + 1) + 1
        · simp [padVec_apply_lt (by omega : d + (k + 1) + 1 ≤ N + 1) _ hi, projVec]
        · rw [padVec_apply_ge (by omega : d + (k + 1) + 1 ≤ N + 1) _ (not_lt.mp hi), hw_ge i (not_lt.mp hi)]
    change (C3.1 * (bordismNormalGaussMap d (k := k + 1) E₁ hE₁_imm (by omega) z).1 * C3.1ᵀ) *ᵥ v = v
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC3inv,
      Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin (N + 1)) ℝ).mp C3.2.1, Matrix.one_mulVec]
  have hQR : Q.1 * R.1 = R.1 := by
    ext i j
    have h1 := congrFun (hQ_fix ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (R.1 *ᵥ EuclideanSpace.single j (1 : ℝ)))
      (by change R.1 *ᵥ (R.1 *ᵥ _) = _; rw [Matrix.mulVec_mulVec, R.2.2.1]; rfl)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
  have hD_tr : (Q.1 - R.1).trace = 0 := by rw [Matrix.trace_sub, Q.2.2.2, R.2.2.2, sub_self]
  have hD_sq : (Q.1 - R.1) * (Q.1 - R.1)ᵀ = Q.1 - R.1 := by
    have hRQ : R.1 * Q.1 = R.1 := by
      have := congrArg Matrix.transpose hQR; rw [Matrix.transpose_mul, Q.2.1, R.2.1] at this; exact this
    rw [Matrix.transpose_sub, Q.2.1, R.2.1, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Q.2.2.1, R.2.2.1, hQR, hRQ]; abel
  have hsum0 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (Q.1 - R.1) i j * (Q.1 - R.1) i j = 0 := by
    have := congrArg Matrix.trace hD_sq; rw [hD_tr] at this; rw [← this, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, Matrix.mul_apply]; rfl
  apply Subtype.ext; ext i j
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _).mp hsum0 i (Finset.mem_univ i)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0 j (Finset.mem_univ j)))

/-- Projection dropping the `(d + k)`-th coordinate from `ℝ^{d+(k+1)+1}` to `ℝ^{d+k+1}`. -/
def bordismDropU (d k : ℕ) :
    EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + k + 1)) :=
  (snocVec (d + k)).toContinuousLinearMap.comp
    ((projVec (by omega : d + k ≤ d + (k + 1) + 1)).prod (EuclideanSpace.proj (Fin.last (d + (k + 1)))))

/-- Embedded shear direction in `ℝ^{d+(k+1)+1}` whose `(d + k)`-th entry is `1`. -/
def shearEmbVec (d k : ℕ) (a : EuclideanSpace ℝ (Fin (d + k + 1))) :
    EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) :=
  (EuclideanSpace.equiv (Fin (d + (k + 1) + 1)) ℝ).symm fun i =>
    if hi : i.1 < d + k then a ⟨i.1, by omega⟩ else if i.1 = d + k then 1 else a (Fin.last (d + k))

/-- One-parameter linear shear family `I → End(ℝ^{d+(k+1)+1})` deforming `id` to projection along `a`. -/
def shearLr (d k : ℕ) (a : EuclideanSpace ℝ (Fin (d + k + 1))) (r : unitInterval) :
    EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) :=
  ContinuousLinearMap.id ℝ _ -
    (r : ℝ) • (EuclideanSpace.proj (⟨d + k, by omega⟩ : Fin (d + (k + 1) + 1))).smulRight (shearEmbVec d k a)

lemma shearLr_u0 (d k : ℕ) (a : EuclideanSpace ℝ (Fin (d + k + 1))) (r : unitInterval)
    (v : EuclideanSpace ℝ (Fin (d + (k + 1) + 1))) (hv : v ⟨d + k, by omega⟩ = 0) :
    shearLr d k a r v = v := by
  simp [shearLr, hv]

lemma shearLr_one_drop (d k : ℕ) (a : EuclideanSpace ℝ (Fin (d + k + 1)))
    (v : EuclideanSpace ℝ (Fin (d + (k + 1) + 1))) :
    bordismDropU d k (shearLr d k a 1 v) = bordismDropU d k v - v ⟨d + k, by omega⟩ • a :=
  PiLp.ext fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [bordismDropU, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe, snocVec_last, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change v (Fin.last (d + (k + 1))) - 1 * (v ⟨d + k, by omega⟩ * shearEmbVec d k a (Fin.last (d + (k + 1)))) =
        v (Fin.last (d + (k + 1))) - v ⟨d + k, by omega⟩ * a (Fin.last (d + k))
      have haL : shearEmbVec d k a (Fin.last (d + (k + 1))) = a (Fin.last (d + k)) := by
        simp [shearEmbVec, show ¬ d + (k + 1) < d + k by omega]
      rw [haL, one_mul]
    · simp only [bordismDropU, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe, snocVec_castSucc, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change v ⟨j.1, by omega⟩ - 1 * (v ⟨d + k, by omega⟩ * shearEmbVec d k a ⟨j.1, by omega⟩) =
        v ⟨j.1, by omega⟩ - v ⟨d + k, by omega⟩ * a j.castSucc
      have haJ : shearEmbVec d k a ⟨j.1, by omega⟩ = a j.castSucc := by simp [shearEmbVec, j.2]; rfl
      rw [haJ, one_mul]

lemma shearLr_one_last_u (d k : ℕ) (a : EuclideanSpace ℝ (Fin (d + k + 1)))
    (v : EuclideanSpace ℝ (Fin (d + (k + 1) + 1))) :
    (shearLr d k a 1 v) ⟨d + k, by omega⟩ = 0 := by
  change v ⟨d + k, by omega⟩ - 1 * (v ⟨d + k, by omega⟩ * shearEmbVec d k a ⟨d + k, by omega⟩) = 0
  have haU : shearEmbVec d k a ⟨d + k, by omega⟩ = 1 := by simp [shearEmbVec]
  rw [haU]; ring

lemma bordismNormalGaussMap_eq_of_normalSubspace_eq_het {d k N : ℕ}
    {U₁ U₂ : Type*} [TopologicalSpace U₁] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) U₁]
    [TopologicalSpace U₂] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) U₂]
    {E₁ : U₁ → EuclideanSpace ℝ (Fin (d + k + 1))} {E₂ : U₂ → EuclideanSpace ℝ (Fin (d + k + 1))}
    (h1 : ∀ z, Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) E₁ z))
    (h2 : ∀ z, Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) E₂ z))
    (hN1 : d + k + 1 ≤ N) {z₁ : U₁} {z₂ : U₂}
    (hsub : normalSubspace (d + 1) E₁ z₁ = normalSubspace (d + 1) E₂ z₂) :
    bordismNormalGaussMap d E₁ h1 hN1 z₁ = bordismNormalGaussMap d E₂ h2 hN1 z₂ := by
  apply Subtype.ext; ext i j
  change (padVec hN1 (normalProj (d + 1) E₁ z₁ (projVec hN1 (EuclideanSpace.single j (1 : ℝ))))) i =
    (padVec hN1 (normalProj (d + 1) E₂ z₂ (projVec hN1 (EuclideanSpace.single j (1 : ℝ))))) i
  simp only [normalProj, hsub]

/-- Restrict a bordism collar diffeomorphism to smaller collar intervals and open subsets. -/
def restrictBordismCollar {d : ℕ} {M U : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) U]
    {J_big J_sub : TopologicalSpace.Opens ℝ} {W_big : TopologicalSpace.Opens U}
    {U' : TopologicalSpace.Opens U} {W_sub : TopologicalSpace.Opens U'}
    (c : Diffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) (M × J_big) W_big ∞)
    (hJ : ∀ r : J_sub, r.1 ∈ J_big) (hW : ∀ z : W_sub, z.1.1 ∈ W_big)
    (hfwdU : ∀ p : M × J_sub, (c (p.1, ⟨p.2.1, hJ p.2⟩)).1 ∈ U')
    (hfwdW : ∀ p : M × J_sub, (⟨(c (p.1, ⟨p.2.1, hJ p.2⟩)).1, hfwdU p⟩ : U') ∈ W_sub)
    (hinvJ : ∀ z : W_sub, (c.symm ⟨z.1.1, hW z⟩).2.1 ∈ J_sub) :
    Diffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) (M × J_sub) W_sub ∞ :=
  let iJ : M × J_sub → M × J_big := fun p => (p.1, ⟨p.2.1, hJ p.2⟩)
  let iW : W_sub → W_big := fun z => ⟨z.1.1, hW z⟩
  have hiJ : ContMDiff ((𝓡 d).prod 𝓘(ℝ, ℝ)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞ iJ :=
    contMDiff_fst.prodMk (contMDiff_opens_mk (f := fun p : M × J_sub => (iJ p).2) (show ContMDiff _ 𝓘(ℝ, ℝ) ∞ (fun p : M × J_sub => p.2.1) from contMDiff_subtype_val.comp contMDiff_snd))
  have hiW : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ iW :=
    contMDiff_opens_mk (f := iW) (show ContMDiff _ _ ∞ (fun z : W_sub => z.1.1) from contMDiff_subtype_val.comp contMDiff_subtype_val)
  { toEquiv :=
      { toFun := fun p => ⟨⟨(c (iJ p)).1, hfwdU p⟩, hfwdW p⟩
        invFun := fun z => ((c.symm (iW z)).1, ⟨(c.symm (iW z)).2.1, hinvJ z⟩)
        left_inv := fun p => have h := (congrArg c.symm (Subtype.ext rfl : iW ⟨⟨(c (iJ p)).1, hfwdU p⟩, hfwdW p⟩ = c (iJ p))).trans (c.symm_apply_apply (iJ p))
          Prod.ext (show (c.symm _).1 = p.1 from congrArg Prod.fst h) (Subtype.ext (show (c.symm _).2.1 = p.2.1 from congrArg (fun q => q.2.1) h))
        right_inv := fun z => Subtype.ext (Subtype.ext <| (congrArg (fun q => (c q).1) (Prod.ext rfl (Subtype.ext rfl) : iJ ((c.symm (iW z)).1, ⟨(c.symm (iW z)).2.1, hinvJ z⟩) = c.symm (iW z))).trans (congrArg Subtype.val (c.apply_symm_apply (iW z)))) }
    contMDiff_toFun := contMDiff_opens_mk <| contMDiff_opens_mk <| (show ContMDiff _ _ ∞ (fun p : M × J_sub => (c (iJ p)).1) from contMDiff_subtype_val.comp (c.contMDiff.comp hiJ))
    contMDiff_invFun := let hsym := c.symm.contMDiff.comp hiW; (contMDiff_fst.comp hsym).prodMk (contMDiff_opens_mk (show ContMDiff _ 𝓘(ℝ, ℝ) ∞ (fun z : W_sub => (c.symm (iW z)).2.1) from contMDiff_subtype_val.comp (contMDiff_snd.comp hsym))) }

/-- Concrete non-vacuous sanity check: `cycle3SO` sends `e_2 ↦ e_4` in `ℝ⁵`. -/
theorem mspinShearHomotopy_sanity :
    ((cycle3SO (p := 2) (N := 4) (by omega)).1 *ᵥ (fun i : Fin 5 => if i.1 = 2 then (1 : ℝ) else 0)) (Fin.last 4) = 1 := by
  rw [cycle3SO_mulVec]; norm_num

end Cycle3AndShearGauss

end SymmetryPhysics.Topology.GeometricBordism.Theta
