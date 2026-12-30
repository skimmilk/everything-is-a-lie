/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.Z2BulkState
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.OSReconstruction
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.Z2D4ReflectionPositivity

/-!
# Site-Plane OS Reflection Positivity, Infinite-Volume OS Hilbert Space & Transfer Semigroup for 4D Pure `ℤ₂` (`∀ β ≥ 0`)

Establishes exact infinite-volume **site-plane Osterwalder–Schrader reflection positivity across
`t = 0`**, rectangular Wilson-loop agreement, uniform strict single-plaquette bound `< 1`, and the
complete complex infinite-volume OS Hilbert space and self-adjoint contractive transfer semigroup
for 4D pure `ℤ₂` Wilson lattice gauge theory for **EVERY `β ≥ 0`**:

1. **Agreement with Rectangular Bulk Wilson Loops (`z2BulkWilson_rect_eq_wilsonRectBulkLimit`):**
   `z2BulkWilson β (rectChainZ2 v₀ R T) = wilsonRectBulkLimit v₀ R T β` for every `β ≥ 0`.
2. **Uniform Strict Single-Plaquette Bound (`z2BulkWilson_refPlaq_lt_one`, `∀ β ≥ 0`):**
   Via a single-link flip bijection (affecting at most 6 incident plaquettes in 4D), proves
   `z2BulkWilson β refSpatialPlaqChainZ2.1 ≤ (1 - exp(-12 β)) / (1 + exp(-12 β)) < 1` for EVERY
   `β ≥ 0` (including `β = 0`, where `ω₀(W_p) = 0`).
3. **Infinite-Volume Site-Plane Reflection Positivity (`z2BulkState_sitePlane_reflection_positive`):**
   Passes to the limit along symmetric cubes `symL (2*n) (2*n) (2*n) n` directly from
   `Z2D4.z2_4d_reflection_positivity`, proving `0 ≤ (z2BulkState β (Θ F * F)).re` and
   `(z2BulkState β (Θ F * F)).im = 0` for EVERY `F : Z2PosTimeObs` and EVERY `β ≥ 0`.
4. **Infinite-Volume OS Hilbert Space, Transfer Semigroup & `dim ≥ 2` (`∀ β ≥ 0`):**
   Constructs `Z2BulkOSHilbert β hβ`, unit vacuum `z2BulkOSVacuum β hβ`, self-adjoint contractive
   transfer semigroup `z2BulkOSTransfer β hβ t` (`T_0 = 1`, `T_{s + t} = T_s ∘L T_t`,
   `T_t = T_1 ^ t`, `IsSelfAdjoint`, `‖T_t‖ ≤ 1`, `T_t Ω = Ω`, `0 ≤ ⟪v, T_{2k} v⟫`), and proves
   `dim ≥ 2` (`z2BulkOSHilbert_nontrivial`) for **EVERY `β ≥ 0`**.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real BigOperators InnerProductSpace
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2 SymmetryPhysics.LatticeGauge.Z2Deconfinement

noncomputable section

/-! ### 1. Exact Agreement with `Z2D4Bulk.wilsonRectBulkLimit` (`∀ β ≥ 0`) -/

lemma rectChainZ2_apply (v₀ : SiteZ4) (R T : ℕ) (e : LinkZ4) :
    (rectChainZ2 v₀ R T).1 e = boundaryZ4 (rectPlaqAtZ4 v₀ R T) e := by
  unfold rectChainZ2 boundaryZ4 rectPlaqAtZ4
  simp only [AddSubgroup.val_finsetSum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have hInj : Set.InjOn (fun xy : Fin R × Fin T => ((⟨(0, 1), by decide⟩ : DirPair4), rectSiteZ4 v₀ xy.1.1 xy.2.1))
      (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by
    have hv := congrArg Prod.snd h
    have h0 := congrFun hv 0; have h1 := congrFun hv 1
    simp only [rectSiteZ4] at h0 h1
    have ha : (a₁ : ℕ) = (a₂ : ℕ) := by exact_mod_cast add_left_cancel h0
    have hb : (b₁ : ℕ) = (b₂ : ℕ) := by exact_mod_cast add_left_cancel h1
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  rw [Finset.sum_image hInj]
  refine Finset.sum_congr rfl fun xy _ => ?_
  have hSite : (fun ρ : Fin 4 => if ρ = 0 then v₀ 0 + (xy.1.1 : ℤ) else if ρ = 1 then v₀ 1 + (xy.2.1 : ℤ) else v₀ ρ) =
      rectSiteZ4 v₀ xy.1.1 xy.2.1 := funext fun ρ => by fin_cases ρ <;> rfl
  change plaqChainZ2Raw _ e = _
  rw [hSite, plaqChainZ2Raw_apply]

/-- **Exact Agreement with `Z2D4Bulk.wilsonRectBulkLimit` (`∀ β ≥ 0`):**
On every `(0, 1)`-plane rectangular Wilson loop `(v₀, R, T)`, `z2BulkWilson β` agrees identically
with `Z2D4Bulk.wilsonRectBulkLimit`. -/
theorem z2BulkWilson_rect_eq_wilsonRectBulkLimit (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    z2BulkWilson β (rectChainZ2 v₀ R T) = wilsonRectBulkLimit v₀ R T β := by
  have h1 := tendsto_z2ChainBoxExpect_centeredBox (rectChainZ2 v₀ R T) hβ
  have h2 := tendsto_wilsonRectBulk_centeredBox_all_beta v₀ R T hβ
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ 0) (loopPadL R T 0)] with n hBox
  have hInRect : RectInBox (centeredBox n).lo (centeredBox n).L v₀ R T := by
    have h0 := hBox 0; have h1' := hBox 1; have h2' := hBox 2; have h3 := hBox 3
    simp [loopPadLo, loopPadL] at h0 h1' h2' h3
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hInChain : ChainInBoxZ2 (centeredBox n).lo (centeredBox n).L (rectChainZ2 v₀ R T).1 := by
    intro e he
    have hne : boundaryZ4 (rectPlaqAtZ4 v₀ R T) e ≠ 0 := by
      rw [← rectChainZ2_apply]; exact Finsupp.mem_support_iff.mp he
    have hEx : ∃ p ∈ rectPlaqAtZ4 v₀ R T, e ∈ plaqEdgesZ4 p := by
      by_contra hAll; push Not at hAll; apply hne
      unfold boundaryZ4; exact Finset.sum_eq_zero fun p hp => if_neg (hAll p hp)
    rcases hEx with ⟨p, hp, hep⟩
    rcases Finset.mem_image.mp hp with ⟨xy, _, rfl⟩
    have h0 := hBox 0; have h1' := hBox 1; have h2' := hBox 2; have h3 := hBox 3
    simp [loopPadLo, loopPadL] at h0 h1' h2' h3
    have ha := xy.1.isLt; have hb := xy.2.isLt
    simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at hep
    rcases hep with rfl | rfl | rfl | rfl <;>
      (intro ρ; fin_cases ρ <;> simp [rectSiteZ4, stepZ4] <;> omega)
  unfold z2ChainBoxExpect wilsonRectBulkExpect
  rw [if_pos hInChain, dif_pos hInRect, ← expectGen4D_const, expectGen4D_eq_gksExpect]
  congr 1
  set A := shiftedRectPlaq4D (L := (centeredBox n).L)
    (v₀ 0 - (centeredBox n).lo 0).toNat (v₀ 1 - (centeredBox n).lo 1).toNat R T
    (by have := hInRect.1; have := hInRect.2.1; omega)
    (by have := hInRect.2.2.1; have := hInRect.2.2.2.1; omega)
    ⟨(v₀ 2 - (centeredBox n).lo 2).toNat, by have := hInRect.2.2.2.2.1; have := hInRect.2.2.2.2.2.1; omega⟩
    ⟨(v₀ 3 - (centeredBox n).lo 3).toNat, by have := hInRect.2.2.2.2.2.2.1; have := hInRect.2.2.2.2.2.2.2; omega⟩
  ext e
  simp only [restrictChainZ2, Z2Deconfinement.boundaryLinks4D, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rectChainZ2_apply, ← shiftedRectPlaq4D_map_eq (centeredBox n).lo (centeredBox n).L v₀ R T hInRect,
    boundaryZ4_shiftedMap_embedLink]

/-! ### 2. Uniform Strict Single-Plaquette Bound `< 1` (`∀ β ≥ 0`) -/

/-- **Uniform Strict Single-Plaquette Bound (`∀ β ≥ 0`):**
The `t = 0` spatial reference plaquette satisfies
`z2BulkWilson β refSpatialPlaqChainZ2.1 ≤ (1 - exp(-12 β)) / (1 + exp(-12 β)) < 1`
for EVERY `β ≥ 0` (including `β = 0`). -/
theorem z2BulkWilson_refPlaq_lt_one {β : ℝ} (hβ : 0 ≤ β) :
    z2BulkWilson β refSpatialPlaqChainZ2.1 < 1 := by
  have hBound : z2BulkWilson β refSpatialPlaqChainZ2.1 ≤
      (1 - Real.exp (-12 * β)) / (1 + Real.exp (-12 * β)) := by
    refine le_of_tendsto (tendsto_z2ChainBoxExpect_centeredBox refSpatialPlaqChainZ2.1 hβ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    let L := (centeredBox n).L
    let lo := (centeredBox n).lo
    let v₀ : Site4D L := fun _ => ⟨n, by simp [L, centeredBox]; omega⟩
    let p₀ : Z2D4.Plaq4D L := ⟨0, 1, ⟨v₀, by decide, by simp [v₀, L, centeredBox]; omega,
      by simp [v₀, L, centeredBox]; omega⟩⟩
    let e₀ : Link4D L := ⟨0, ⟨v₀, by simp [v₀, L, centeredBox]; omega⟩⟩
    have hp₀Emb : shiftedEmbedPlaq4D lo p₀ = refSpatialPlaqZ4 := by
      refine Prod.ext rfl (funext fun ρ => ?_)
      simp [shiftedEmbedPlaq4D_apply, p₀, v₀, lo, centeredBox, shiftSiteZ4, embedSite4D, refSpatialPlaqZ4]
    have he₀Emb : shiftedEmbedLink4D lo e₀ = (0, 0) := by
      refine Prod.ext rfl (funext fun ρ => ?_)
      simp [shiftedEmbedLink4D_apply, e₀, v₀, lo, centeredBox, shiftSiteZ4, embedSite4D]
    have hIn : ChainInBoxZ2 lo L refSpatialPlaqChainZ2.1.1 := by
      intro e he
      have hne : plaqChainZ2Raw refSpatialPlaqZ4 e ≠ 0 := Finsupp.mem_support_iff.mp he
      rw [plaqChainZ2Raw_apply] at hne
      have hMem : e ∈ plaqEdgesZ4 refSpatialPlaqZ4 := by by_contra hNot; simp [hNot] at hne
      simp only [refSpatialPlaqZ4, plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at hMem
      rcases hMem with rfl | rfl | rfl | rfl <;>
        (intro ρ; fin_cases ρ <;> simp [lo, L, centeredBox, stepZ4] <;> omega)
    have hRestEq : restrictChainZ2 lo L refSpatialPlaqChainZ2.1.1 = plaq4DEdges p₀ := by
      ext e; simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and]
      change plaqChainZ2Raw refSpatialPlaqZ4 (shiftedEmbedLink4D lo e) = 1 ↔ _
      rw [plaqChainZ2Raw_apply, ← hp₀Emb, shiftedEmbedPlaq4D_edges]
      by_cases h : e ∈ plaq4DEdges p₀ <;> simp [h]
    let flip : Z2Config4D L → Z2Config4D L := fun U e => U e + if e = e₀ then 1 else 0
    have hInvol : Function.Involutive flip := fun U => by
      funext e; simp only [flip, add_assoc]; split_ifs <;> simp [z2_add_self]
    have he₀Mem : e₀ ∈ plaq4DEdges p₀ := Finset.mem_insert_self _ _
    have hPlaqFlip : ∀ (U : Z2Config4D L) (q : Z2D4.Plaq4D L),
        plaqZ2_4D (flip U) q = plaqZ2_4D U q + if e₀ ∈ plaq4DEdges q then 1 else 0 := fun U q => by
      unfold plaqZ2_4D; simp only [flip, Finset.sum_add_distrib]; congr 1
      by_cases hq : e₀ ∈ plaq4DEdges q
      · rw [if_pos hq, Finset.sum_eq_single e₀ (fun e _ hne => if_neg hne) (fun h => absurd hq h), if_pos rfl]
      · rw [if_neg hq]; exact Finset.sum_eq_zero fun e he => if_neg fun hEq : e = e₀ => hq (hEq ▸ he)
    have hSpinFlip : ∀ U : Z2Config4D L,
        spinProd (flip U) (plaq4DEdges p₀) = -spinProd U (plaq4DEdges p₀) := fun U => by
      have hSp : ∀ V : Z2Config4D L, spinProd V (plaq4DEdges p₀) = z2Spin (plaqZ2_4D V p₀) := fun V => by
        simp [spinProd, plaqZ2_4D, z2Spin_sum]
      rw [hSp, hSp, hPlaqFlip U p₀, if_pos he₀Mem, z2Spin_add, z2Spin_one]; ring
    let incSet : Finset (Z2D4.Plaq4D L) := Finset.univ.filter fun q => e₀ ∈ plaq4DEdges q
    have hCard : incSet.card ≤ 6 := by
      have hSub : incSet.map (shiftedEmbedPlaq4D lo) ⊆ incidentPlaqsZ4 (0, 0) := by
        intro r hr
        rcases Finset.mem_map.mp hr with ⟨q, hq, rfl⟩
        refine mem_incidentPlaqsZ4_of_mem_edges ?_
        rw [← he₀Emb, shiftedEmbedPlaq4D_edges]
        exact Finset.mem_map_of_mem _ (Finset.mem_filter.mp hq).2
      calc incSet.card = (incSet.map (shiftedEmbedPlaq4D lo)).card := (Finset.card_map _).symm
        _ ≤ (incidentPlaqsZ4 (0, 0)).card := Finset.card_le_card hSub
        _ ≤ 6 := card_incidentPlaqsZ4_le_six (0, 0)
    have hWtRatio : ∀ U : Z2Config4D L,
        Real.exp (-12 * β) * boltzmannWeight4D β U ≤ boltzmannWeight4D β (flip U) := fun U => by
      unfold boltzmannWeight4D; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hDiff : (∑ q : Z2D4.Plaq4D L, z2Spin (plaqZ2_4D U q)) -
          (∑ q : Z2D4.Plaq4D L, z2Spin (plaqZ2_4D (flip U) q)) ≤ 12 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ q : Z2D4.Plaq4D L, (z2Spin (plaqZ2_4D U q) - z2Spin (plaqZ2_4D (flip U) q))
            = ∑ q ∈ incSet, (z2Spin (plaqZ2_4D U q) - z2Spin (plaqZ2_4D (flip U) q)) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hq : e₀ ∈ plaq4DEdges q
              · rw [if_pos hq]
              · rw [if_neg hq, hPlaqFlip U q, if_neg hq, add_zero, sub_self]
          _ ≤ ∑ _q ∈ incSet, (2 : ℝ) := Finset.sum_le_sum fun q _ => by
              rcases z2_cases (plaqZ2_4D U q) with h1 | h1 <;>
                rcases z2_cases (plaqZ2_4D (flip U) q) with h2 | h2 <;>
                (simp [h1, h2, z2Spin_zero, z2Spin_one]; try norm_num)
          _ = (incSet.card : ℝ) * 2 := by simp
          _ ≤ 6 * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by norm_num)
          _ = 12 := by norm_num
      nlinarith
    set Z := partitionFn4D L β
    set N := ∑ U : Z2Config4D L, spinProd U (plaq4DEdges p₀) * boltzmannWeight4D β U
    have hZpos : 0 < Z := partitionFn4D_pos L β
    have hMonoSum : Real.exp (-12 * β) * (Z + N) ≤ Z - N := by
      have h1 : Z + N = ∑ U : Z2Config4D L, (1 + spinProd U (plaq4DEdges p₀)) * boltzmannWeight4D β U := by
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib]; rfl
      have h2 : Z - N = ∑ U : Z2Config4D L, (1 - spinProd U (plaq4DEdges p₀)) * boltzmannWeight4D β U := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]; rfl
      have hReindex : ∑ U : Z2Config4D L, (1 + spinProd U (plaq4DEdges p₀)) * boltzmannWeight4D β (flip U) =
          ∑ U : Z2Config4D L, (1 - spinProd U (plaq4DEdges p₀)) * boltzmannWeight4D β U := by
        rw [← Equiv.sum_comp hInvol.toPerm (fun U => (1 - spinProd U (plaq4DEdges p₀)) * boltzmannWeight4D β U)]
        refine Finset.sum_congr rfl fun U _ => ?_
        change (1 + spinProd U (plaq4DEdges p₀)) * boltzmannWeight4D β (flip U) =
          (1 - spinProd (flip U) (plaq4DEdges p₀)) * boltzmannWeight4D β (flip U)
        rw [hSpinFlip U]; ring
      rw [h1, h2, ← hReindex, Finset.mul_sum]
      refine Finset.sum_le_sum fun U _ => ?_
      have hNN : 0 ≤ 1 + spinProd U (plaq4DEdges p₀) := by
        rcases spinProd_cases U (plaq4DEdges p₀) with h | h <;> linarith
      calc Real.exp (-12 * β) * ((1 + spinProd U (plaq4DEdges p₀)) * boltzmannWeight4D β U)
          = (1 + spinProd U (plaq4DEdges p₀)) * (Real.exp (-12 * β) * boltzmannWeight4D β U) := by ring
        _ ≤ (1 + spinProd U (plaq4DEdges p₀)) * boltzmannWeight4D β (flip U) :=
          mul_le_mul_of_nonneg_left (hWtRatio U) hNN
    unfold z2ChainBoxExpect; rw [if_pos hIn, hRestEq, gksExpect_const_eq_sum]
    change N / Z ≤ (1 - Real.exp (-12 * β)) / (1 + Real.exp (-12 * β))
    have hEpos : 0 < Real.exp (-12 * β) := Real.exp_pos _
    rw [div_le_div_iff₀ hZpos (by linarith)]
    linarith [hMonoSum]
  have hLt : (1 - Real.exp (-12 * β)) / (1 + Real.exp (-12 * β)) < 1 := by
    have hEpos : 0 < Real.exp (-12 * β) := Real.exp_pos _
    rw [div_lt_one (by linarith)]; linarith
  exact hBound.trans_lt hLt

/-! ### 3. Infinite-Volume Site-Plane OS Reflection Positivity (`∀ β ≥ 0`) -/

private lemma centeredBoxL_eq_symL (n : ℕ) :
    (centeredBox n).L = symL (2 * n) (2 * n) (2 * n) n := by
  funext ρ; fin_cases ρ <;> rfl

private lemma isExhaustionZ4_symCube :
    IsExhaustionZ4 (fun n => (centeredBox n).lo) (fun n => symL (2 * n) (2 * n) (2 * n) n) := by
  have hEq : (fun n => symL (2 * n) (2 * n) (2 * n) n) = fun n => (centeredBox n).L :=
    funext fun n => (centeredBoxL_eq_symL n).symm
  rw [hEq]; exact isExhaustionZ4_centeredBox

private lemma tendsto_z2BoxState_symCube {β : ℝ} (hβ : 0 ≤ β) (F : Z2LocalObs) :
    Tendsto (fun n => z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β F)
      atTop (nhds (z2BulkState β F)) := by
  have hEq : (fun n => z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β F) =
      fun n => z2BoxState (centeredBox n).lo (centeredBox n).L β F :=
    funext fun n => by rw [centeredBoxL_eq_symL n]
  rw [hEq]; exact tendsto_z2BoxState_centeredBox hβ F

private lemma shiftedEmbedLink4D_reflectLink4D (n : ℕ) (e : Link4D (symL (2 * n) (2 * n) (2 * n) n)) :
    shiftedEmbedLink4D (centeredBox n).lo (reflectLink4D e) =
      sitePlaneReflectLinkZ4 (shiftedEmbedLink4D (centeredBox n).lo e) := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩
  by_cases h3 : μ = 3
  · subst h3
    have ht : (v 3).1 < 2 * n := hμ
    have hR : reflectLink4D (Lx := 2 * n) (Ly := 2 * n) (Lz := 2 * n) (T := n) ⟨3, ⟨v, hμ⟩⟩ =
        ⟨3, ⟨reflectTimeEdge4D v hμ, by
          show (reflectTimeEdge4D v hμ 3).1 < 2 * n
          simp only [reflectTimeEdge4D, Function.update_self]; omega⟩⟩ := by
      unfold reflectLink4D; dsimp only [Equiv.coe_fn_mk]
      change (if h : (3 : Fin 4) = 3 then _ else _) = _; rw [dif_pos rfl]
    rw [hR]
    refine Prod.ext rfl (funext fun ρ => ?_)
    unfold sitePlaneReflectLinkZ4; simp only [shiftedEmbedLink4D_apply, ↓reduceIte, shiftSiteZ4,
      embedSite4D, centeredBox]
    by_cases hρ : ρ = 3
    · subst hρ; simp only [reflectTimeEdge4D, Function.update_self]; omega
    · simp only [reflectTimeEdge4D]; rw [Function.update_of_ne hρ, Function.update_of_ne hρ]
      rfl
  · have hR : reflectLink4D (Lx := 2 * n) (Ly := 2 * n) (Lz := 2 * n) (T := n) ⟨μ, ⟨v, hμ⟩⟩ =
        ⟨μ, ⟨reflectSite4D v, by
          show (reflectSite4D v μ).1 < symL (2 * n) (2 * n) (2 * n) n μ
          rw [reflectSite4D, Function.update_of_ne h3]; exact hμ⟩⟩ := by
      unfold reflectLink4D; dsimp only [Equiv.coe_fn_mk]
      change (if h : μ = 3 then _ else _) = _; rw [dif_neg h3]
    rw [hR]
    unfold sitePlaneReflectLinkZ4; simp only [shiftedEmbedLink4D_apply, h3, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ
      have hL3 : symL (2 * n) (2 * n) (2 * n) n 3 = 2 * n := rfl
      have hle : (v 3).1 ≤ 2 * n := by have := (v 3).2; omega
      simp only [reflectSite4D, Function.update_self, sitePlaneReflectSiteZ4_three,
        shiftSiteZ4, embedSite4D, centeredBox]; omega
    · simp only [reflectSite4D, sitePlaneReflectSiteZ4]
      rw [Function.update_of_ne hρ]
      simp only [shiftSiteZ4, embedSite4D]
      rw [Function.update_of_ne hρ]

private lemma evalZ2ObsBox_sitePlaneReflect (n : ℕ) (F : Z2LocalObs)
    (U : Z2Config4D (symL (2 * n) (2 * n) (2 * n) n)) :
    evalZ2ObsBox (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) (z2ObsSitePlaneReflect F) U =
      starRingEnd ℂ (evalZ2ObsBox (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) F (reflectConfig4D U)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalZ2ObsBox_zero]
  | add a b iha ihb => rw [map_add, evalZ2ObsBox_add, evalZ2ObsBox_add, map_add, iha, ihb]
  | single J c =>
    rw [z2ObsSitePlaneReflect, groupAlgAntiInvol_single, evalZ2ObsBox_single, evalZ2ObsBox_single,
      map_mul, Complex.conj_ofReal]
    congr 2
    unfold spinProd
    refine Finset.prod_bij (fun e _ => reflectLink4D e)
      (fun e he => by
        simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rw [show (sitePlaneReflectChainZ2 J).1 = sitePlaneReflectChainZ2Raw J.1 from rfl,
          sitePlaneReflectChainZ2Raw_apply] at he
        rwa [shiftedEmbedLink4D_reflectLink4D])
      (fun e₁ _ e₂ _ h => reflectLink4D.injective h)
      (fun e he => ⟨reflectLink4D e, by
        simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rw [show (sitePlaneReflectChainZ2 J).1 = sitePlaneReflectChainZ2Raw J.1 from rfl,
          sitePlaneReflectChainZ2Raw_apply]
        rwa [shiftedEmbedLink4D_reflectLink4D, sitePlaneReflectLinkZ4_invol], reflectLink4D_invol e⟩)
      (fun e _ => by simp [reflectConfig4D])

/-- Exact site-plane reflection invariance of `z2BulkWilson β` (`∀ β ≥ 0`). -/
theorem z2BulkWilson_sitePlane_reflect {β : ℝ} (hβ : 0 ≤ β) (J : ClosedChainZ2) :
    z2BulkWilson β (sitePlaneReflectChainZ2 J) = z2BulkWilson β J := by
  have h1 := tendsto_z2BoxState_symCube hβ (z2WilsonObs (sitePlaneReflectChainZ2 J))
  have h2 := tendsto_z2BoxState_symCube hβ (z2WilsonObs J)
  have hEq : ∀ n, z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β
      (z2WilsonObs (sitePlaneReflectChainZ2 J)) =
      starRingEnd ℂ (z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β (z2WilsonObs J)) := fun n => by
    unfold z2BoxState; rw [map_div₀, Complex.conj_ofReal, map_sum]; congr 1
    have hReindex := Equiv.sum_comp (reflectConfig4DEquiv (2 * n) (2 * n) (2 * n) n)
      (fun U => starRingEnd ℂ (evalZ2ObsBox (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n)
        (z2WilsonObs J) U * (boltzmannWeight4D β U : ℂ)))
    rw [← hReindex]
    refine Finset.sum_congr rfl fun U _ => ?_
    change evalZ2ObsBox _ _ (z2WilsonObs (sitePlaneReflectChainZ2 J)) U * (boltzmannWeight4D β U : ℂ) =
      starRingEnd ℂ (evalZ2ObsBox _ _ (z2WilsonObs J) (reflectConfig4D U) * (boltzmannWeight4D β (reflectConfig4D U) : ℂ))
    rw [map_mul, Complex.conj_ofReal, boltzmannWeight4D_reflect,
      ← evalZ2ObsBox_sitePlaneReflect, z2ObsSitePlaneReflect_wilson]
  have hLim1 : Tendsto (fun n => z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β
      (z2WilsonObs (sitePlaneReflectChainZ2 J))) atTop (nhds (starRingEnd ℂ (z2BulkState β (z2WilsonObs J)))) := by
    simp_rw [hEq]; exact Complex.continuous_conj.continuousAt.tendsto.comp h2
  have hC := tendsto_nhds_unique h1 hLim1
  rw [z2BulkState_wilson, z2BulkState_wilson, Complex.conj_ofReal] at hC
  exact Complex.ofReal_injective hC

/-- **Infinite-Volume Site-Plane OS Reflection Positivity for 4D Pure `ℤ₂` (`∀ β ≥ 0`):**
Passing to the limit along symmetric cubes `[-n, n]⁴` from `Z2D4.z2_4d_reflection_positivity`,
for EVERY positive-time local observable `F : Z2PosTimeObs` (supported on `t ≥ 0`) and EVERY
`β ≥ 0`, `0 ≤ (z2BulkState β (Θ F * F)).re` and `(z2BulkState β (Θ F * F)).im = 0`. -/
theorem z2BulkState_sitePlane_reflection_positive {β : ℝ} (hβ : 0 ≤ β) (F : Z2PosTimeObs) :
    0 ≤ (z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).re ∧
    (z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).im = 0 := by
  have hSuppAll : ∀ (n : ℕ) u0 uPlus uMinus₁ uMinus₂,
      evalZ2ObsBox (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) (z2PosToLocal F)
        (mergeConfig4D u0 uPlus uMinus₁) =
      evalZ2ObsBox (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) (z2PosToLocal F)
        (mergeConfig4D u0 uPlus uMinus₂) := by
    intro n u0 uPlus uMinus₁ uMinus₂
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp [evalZ2ObsBox_zero]
    | add a b iha ihb => rw [map_add, evalZ2ObsBox_add, evalZ2ObsBox_add, iha, ihb]
    | single J c =>
      have hMap : z2PosToLocal (AddMonoidAlgebra.single J c) = AddMonoidAlgebra.single J.1 c := by
        simp [z2PosToLocal]
      rw [hMap, evalZ2ObsBox_single, evalZ2ObsBox_single]; congr 2
      unfold spinProd; refine Finset.prod_congr rfl fun e he => ?_
      have h1 : J.1.1 (shiftedEmbedLink4D (centeredBox n).lo e) = 1 := (Finset.mem_filter.mp he).2
      have hPosT : 0 ≤ (shiftedEmbedLink4D (centeredBox n).lo e).2 3 :=
        J.2 _ (Finsupp.mem_support_iff.mpr (by rw [h1]; decide))
      simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, centeredBox] at hPosT
      have hGe : n ≤ (e.2.1 3).1 := by omega
      by_cases hm : isMidLink4D e
      · simp only [mergeConfig4D, dif_pos hm]
      · have hp : isPosLink4D e := by
          simp only [isMidLink4D] at hm; simp only [isPosLink4D]
          by_cases h3 : e.1 = 3 <;> [exact Or.inr ⟨h3, hGe⟩; (simp_all; omega)]
        simp only [mergeConfig4D, dif_neg hm, dif_pos hp]
  have hLim := tendsto_z2BoxState_symCube hβ (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)
  have hBoxRP : ∀ n : ℕ,
      0 ≤ (z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β
        (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).re ∧
      (z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β
        (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).im = 0 := fun n => by
    let Fbox : Z2Config4D (symL (2 * n) (2 * n) (2 * n) n) → ℂ :=
      evalZ2ObsBox (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) (z2PosToLocal F)
    have hSuppRe : SupportedInPosHalf4D (fun U => (Fbox U).re) := fun u0 uP uM₁ uM₂ =>
      congrArg Complex.re (hSuppAll n u0 uP uM₁ uM₂)
    have hSuppIm : SupportedInPosHalf4D (fun U => (Fbox U).im) := fun u0 uP uM₁ uM₂ =>
      congrArg Complex.im (hSuppAll n u0 uP uM₁ uM₂)
    have hRPRe := z2_4d_reflection_positivity β hSuppRe
    have hRPIm := z2_4d_reflection_positivity β hSuppIm
    have hReEq : (z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β
        (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).re =
        osExpect4D β (fun U => (Fbox U).re) (fun U => (Fbox U).re) +
        osExpect4D β (fun U => (Fbox U).im) (fun U => (Fbox U).im) := by
      unfold z2BoxState osExpect4D
      rw [Complex.div_ofReal_re, ← add_div, ← Finset.sum_add_distrib, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun U _ => ?_
      rw [evalZ2ObsBox_mul, evalZ2ObsBox_sitePlaneReflect, mul_comm, Complex.re_ofReal_mul]
      change boltzmannWeight4D β U * (starRingEnd ℂ (Fbox (reflectConfig4D U)) * Fbox U).re = _
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hImEq : (z2BoxState (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n) β
        (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).im = 0 := by
      unfold z2BoxState; rw [Complex.div_ofReal_im, Complex.im_sum]
      have hNum : (∑ U : Z2Config4D (symL (2 * n) (2 * n) (2 * n) n),
          (evalZ2ObsBox (centeredBox n).lo (symL (2 * n) (2 * n) (2 * n) n)
            (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F) U * (boltzmannWeight4D β U : ℂ)).im) =
          (∑ U, boltzmannWeight4D β U * (Fbox (reflectConfig4D U)).re * (Fbox U).im) -
          (∑ U, boltzmannWeight4D β U * (Fbox (reflectConfig4D U)).im * (Fbox U).re) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun U _ => ?_
        rw [evalZ2ObsBox_mul, evalZ2ObsBox_sitePlaneReflect, mul_comm, Complex.im_ofReal_mul]
        change boltzmannWeight4D β U * (starRingEnd ℂ (Fbox (reflectConfig4D U)) * Fbox U).im = _
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      have hSymmSum : (∑ U : Z2Config4D (symL (2 * n) (2 * n) (2 * n) n),
          boltzmannWeight4D β U * (Fbox (reflectConfig4D U)).re * (Fbox U).im) =
          ∑ U, boltzmannWeight4D β U * (Fbox (reflectConfig4D U)).im * (Fbox U).re := by
        rw [← Equiv.sum_comp (reflectConfig4DEquiv (2 * n) (2 * n) (2 * n) n)]
        refine Finset.sum_congr rfl fun U _ => ?_
        change boltzmannWeight4D β (reflectConfig4D U) * (Fbox (reflectConfig4D (reflectConfig4D U))).re *
          (Fbox (reflectConfig4D U)).im = _
        rw [boltzmannWeight4D_reflect, reflectConfig4D_invol]; ring
      rw [hNum, hSymmSum, sub_self, zero_div]
    exact ⟨by rw [hReEq]; exact add_nonneg hRPRe hRPIm, hImEq⟩
  exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hLim)
      (Eventually.of_forall fun n => (hBoxRP n).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hLim)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hBoxRP n).2.symm)⟩

/-! ### 4. Infinite-Volume OS Hilbert Space, Self-Adjoint Contractive Transfer Semigroup & `dim ≥ 2` -/

private lemma z2BulkState_sitePlaneReflect_mul (β : ℝ) (F G : Z2PosTimeObs) :
    z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal G) =
      F.coeff.sum fun a x => G.coeff.sum fun b y =>
        starRingEnd ℂ x * y * (z2BulkWilson β (sitePlaneReflectChainZ2 a.1 + b.1) : ℂ) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, add_mul, map_add, ih₁, ih₂, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by simp [map_add, add_mul])]
  | single a x =>
    have hMapF : z2PosToLocal (AddMonoidAlgebra.single a x) = AddMonoidAlgebra.single a.1 x := by
      simp [z2PosToLocal]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, mul_add, map_add, ih₁, ih₂, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    | single b y =>
      have hMapG : z2PosToLocal (AddMonoidAlgebra.single b y) = AddMonoidAlgebra.single b.1 y := by
        simp [z2PosToLocal]
      rw [hMapF, hMapG, z2ObsSitePlaneReflect, groupAlgAntiInvol_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      have hS : AddMonoidAlgebra.single (sitePlaneReflectChainZ2 a.1 + b.1) (starRingEnd ℂ x * y) =
          (starRingEnd ℂ x * y) • z2WilsonObs (sitePlaneReflectChainZ2 a.1 + b.1) := by
        rw [z2WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hS, map_smul, z2BulkState_wilson, smul_eq_mul]

/-- Site-plane OS kernel data for 4D pure `ℤ₂` Wilson LGT at coupling `β ≥ 0`. -/
def z2OSKernelData (β : ℝ) (hβ : 0 ≤ β) : OSKernelData PosTimeClosedChainZ2 where
  K a b := z2BulkWilson β (sitePlaneReflectChainZ2 a.1 + b.1)
  zero := 0
  shift k a := posTimeShiftChainZ2 k a
  symm a b := by
    rw [← z2BulkWilson_sitePlane_reflect hβ (sitePlaneReflectChainZ2 a.1 + b.1),
      map_add, sitePlaneReflectChainZ2_invol, add_comm]
  abs_le_one a b := by
    have hB := z2BulkWilson_bounds (sitePlaneReflectChainZ2 a.1 + b.1) hβ
    rw [abs_of_nonneg hB.1]; exact hB.2
  zero_zero := by
    have h0 : sitePlaneReflectChainZ2 (0 : PosTimeClosedChainZ2).1 + (0 : PosTimeClosedChainZ2).1 = 0 := by simp
    rw [h0]; exact z2BulkWilson_zero hβ
  shift_zero := posTimeShiftChainZ2_zero
  shift_add := posTimeShiftChainZ2_add
  shift_zero_elem t := map_zero (posTimeShiftChainZ2 t)
  shift_symm t a b := by
    change z2BulkWilson β (sitePlaneReflectChainZ2 (translateChainZ2 (timeShiftVecZ4 (t : ℤ)) a.1) + b.1) =
      z2BulkWilson β (sitePlaneReflectChainZ2 a.1 + translateChainZ2 (timeShiftVecZ4 (t : ℤ)) b.1)
    rw [sitePlaneReflectChainZ2_translate_time,
      ← z2BulkWilson_translate (timeShiftVecZ4 (t : ℤ)) _ hβ, map_add, ← translateChainZ2_add]
    have hZ : timeShiftVecZ4 (t : ℤ) + timeShiftVecZ4 (-(t : ℤ)) = 0 := funext fun ρ => by
      by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
    rw [hZ, translateChainZ2_zero]
  os_pos f := by
    let F : Z2PosTimeObs := f.sum fun a x => AddMonoidAlgebra.single a (x : ℂ)
    have hCoeffMap : ∀ g : PosTimeClosedChainZ2 →₀ ℝ,
        (g.sum fun a x => AddMonoidAlgebra.single a (x : ℂ)).coeff = g.mapRange Complex.ofReal rfl := fun g => by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp),
          AddMonoidAlgebra.coeff_add, ih₁, ih₂, Finsupp.mapRange_add (fun _ _ => by simp)]
      | single a x =>
        rw [Finsupp.sum_single_index (by simp), AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single]
    have hFcoeff : F.coeff = f.mapRange Complex.ofReal rfl := hCoeffMap f
    have hRP := (z2BulkState_sitePlane_reflection_positive hβ F).1
    rw [z2BulkState_sitePlaneReflect_mul, hFcoeff] at hRP
    have hEq : (f.mapRange Complex.ofReal rfl).sum (fun a x => (f.mapRange Complex.ofReal rfl).sum
        fun b y => starRingEnd ℂ x * y * (z2BulkWilson β (sitePlaneReflectChainZ2 a.1 + b.1) : ℂ)) =
        ((f.sum fun a x => f.sum fun b y => x * y * z2BulkWilson β (sitePlaneReflectChainZ2 a.1 + b.1) : ℝ) : ℂ) := by
      change (f.mapRange Complex.ofReal rfl).sum _ =
        ((∑ a ∈ f.support, ∑ b ∈ f.support,
          f a * f b * z2BulkWilson β (sitePlaneReflectChainZ2 a.1 + b.1) : ℝ) : ℂ)
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => by simp),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => by simp),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_; simp [Complex.conj_ofReal]
    rw [hEq, Complex.ofReal_re] at hRP; exact hRP

/-- **Infinite-Volume Complete Complex OS Hilbert Space `Z2BulkOSHilbert β hβ`** for 4D pure `ℤ₂`
Wilson LGT under site-plane reflection across `t = 0` (`∀ β ≥ 0`). -/
abbrev Z2BulkOSHilbert (β : ℝ) (hβ : 0 ≤ β) : Type := OSHilbertC (z2OSKernelData β hβ)

/-- Canonical complex linear embedding `Z2PosTimeObs →ₗ[ℂ] Z2BulkOSHilbert β hβ`. -/
def z2BulkOSEmbed (β : ℝ) (hβ : 0 ≤ β) : Z2PosTimeObs →ₗ[ℂ] Z2BulkOSHilbert β hβ where
  toFun F := osEmbed (z2OSKernelData β hβ) F.coeff
  map_add' F₁ F₂ := by rw [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' c F := by simp [AddMonoidAlgebra.coeff_smul]

@[simp] theorem z2BulkOSEmbed_inner {β : ℝ} (hβ : 0 ≤ β) (F G : Z2PosTimeObs) :
    ⟪z2BulkOSEmbed β hβ F, z2BulkOSEmbed β hβ G⟫_ℂ =
      z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal G) := by
  change ⟪osEmbed (z2OSKernelData β hβ) F.coeff, osEmbed (z2OSKernelData β hβ) G.coeff⟫_ℂ = _
  rw [osEmbed_inner, z2BulkState_sitePlaneReflect_mul]; rfl

/-- Unit vacuum vector `Ω_β = [1]` in `Z2BulkOSHilbert β hβ`. -/
def z2BulkOSVacuum (β : ℝ) (hβ : 0 ≤ β) : Z2BulkOSHilbert β hβ := osVacuum (z2OSKernelData β hβ)

theorem z2BulkOSVacuum_eq_embed_one {β : ℝ} (hβ : 0 ≤ β) :
    z2BulkOSVacuum β hβ = z2BulkOSEmbed β hβ 1 := rfl

theorem z2BulkOSVacuum_norm {β : ℝ} (hβ : 0 ≤ β) : ‖z2BulkOSVacuum β hβ‖ = 1 :=
  osVacuum_norm (z2OSKernelData β hβ)

/-- **Infinite-Volume Self-Adjoint Contractive OS Transfer Semigroup (`∀ β ≥ 0`, `t : ℕ`).** -/
def z2BulkOSTransfer (β : ℝ) (hβ : 0 ≤ β) (t : ℕ) :
    Z2BulkOSHilbert β hβ →L[ℂ] Z2BulkOSHilbert β hβ :=
  osTransferOp (z2OSKernelData β hβ) t

theorem z2BulkOSTransfer_zero {β : ℝ} (hβ : 0 ≤ β) : z2BulkOSTransfer β hβ 0 = 1 :=
  osTransferOp_zero (z2OSKernelData β hβ)
theorem z2BulkOSTransfer_add {β : ℝ} (hβ : 0 ≤ β) (s t : ℕ) :
    z2BulkOSTransfer β hβ (s + t) = (z2BulkOSTransfer β hβ s).comp (z2BulkOSTransfer β hβ t) :=
  osTransferOp_add (z2OSKernelData β hβ) s t
theorem z2BulkOSTransfer_eq_pow {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    z2BulkOSTransfer β hβ t = (z2BulkOSTransfer β hβ 1) ^ t :=
  osTransferOp_eq_pow (z2OSKernelData β hβ) t
theorem z2BulkOSTransfer_isSelfAdjoint {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    IsSelfAdjoint (z2BulkOSTransfer β hβ t) :=
  osTransferOp_isSelfAdjoint (z2OSKernelData β hβ) t
theorem z2BulkOSTransfer_adjoint {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    ContinuousLinearMap.adjoint (z2BulkOSTransfer β hβ t) = z2BulkOSTransfer β hβ t :=
  osTransferOp_adjoint (z2OSKernelData β hβ) t
theorem z2BulkOSTransfer_norm_le_one {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    ‖z2BulkOSTransfer β hβ t‖ ≤ 1 :=
  osTransferOp_norm_le_one (z2OSKernelData β hβ) t
theorem z2BulkOSTransfer_vacuum {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    z2BulkOSTransfer β hβ t (z2BulkOSVacuum β hβ) = z2BulkOSVacuum β hβ :=
  osTransferOp_vacuum (z2OSKernelData β hβ) t
theorem z2BulkOSTransfer_even_pos {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (v : Z2BulkOSHilbert β hβ) :
    0 ≤ (⟪v, z2BulkOSTransfer β hβ (2 * k) v⟫_ℂ).re ∧
    (⟪v, z2BulkOSTransfer β hβ (2 * k) v⟫_ℂ).im = 0 :=
  osTransferOp_even_pos (z2OSKernelData β hβ) k v

theorem z2BulkOSTransfer_embed {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) (F : Z2PosTimeObs) :
    z2BulkOSTransfer β hβ t (z2BulkOSEmbed β hβ F) = z2BulkOSEmbed β hβ (z2PosTimeShift t F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single a c =>
    change osTransferOp (z2OSKernelData β hβ) t (osEmbed (z2OSKernelData β hβ) (AddMonoidAlgebra.single a c).coeff) =
      osEmbed (z2OSKernelData β hβ) (z2PosTimeShift t (AddMonoidAlgebra.single a c)).coeff
    have hSh : z2PosTimeShift t (AddMonoidAlgebra.single a c) =
        AddMonoidAlgebra.single (posTimeShiftChainZ2 t a) c := by simp [z2PosTimeShift]
    rw [hSh, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, osTransferOp_osEmbed,
      osTimeShiftLin_single]; rfl

/-- **Unconditional Non-Triviality (`dim ≥ 2`, `∀ β ≥ 0`, including `β = 0`):**
Under site-plane reflection across `t = 0`, the centered `t = 0` spatial plaquette fluctuation
`v = [W_{p₀} - ω_β(W_{p₀}) · 1]` in `Z2BulkOSHilbert β hβ` is orthogonal to `Ω_β`, nonzero,
and linearly independent of `Ω_β` (`2 ≤ Module.rank ℂ (Z2BulkOSHilbert β hβ)`) for EVERY `β ≥ 0`.
This `dim ≥ 2` bound uses a spatial loop in `t = 0` and does not show a non-vacuum state
surviving `T_1` (for `ℤ₂` at `β = 0`, `T_1` sends the `t = 0` plaquette state to `0`). -/
theorem z2BulkOSHilbert_nontrivial {β : ℝ} (hβ : 0 ≤ β) :
    let v := osFluctuation (z2OSKernelData β hβ) refSpatialPlaqChainZ2
    ⟪z2BulkOSVacuum β hβ, v⟫_ℂ = 0 ∧ 0 < ‖v‖ ^ 2 ∧ v ≠ 0 ∧
      LinearIndependent ℂ ![z2BulkOSVacuum β hβ, v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (Z2BulkOSHilbert β hβ) := by
  have hDiag : (z2OSKernelData β hβ).K refSpatialPlaqChainZ2 refSpatialPlaqChainZ2 = 1 := by
    change z2BulkWilson β (sitePlaneReflectChainZ2 refSpatialPlaqChainZ2.1 + refSpatialPlaqChainZ2.1) = 1
    rw [sitePlaneReflectChainZ2_refSpatialPlaq, closedChainZ2_add_self]
    exact z2BulkWilson_zero hβ
  have hOff : |(z2OSKernelData β hβ).K (z2OSKernelData β hβ).zero refSpatialPlaqChainZ2| < 1 := by
    change |z2BulkWilson β (sitePlaneReflectChainZ2 0 + refSpatialPlaqChainZ2.1)| < 1
    rw [map_zero, zero_add, abs_of_nonneg (z2BulkWilson_bounds _ hβ).1]
    exact z2BulkWilson_refPlaq_lt_one hβ
  exact osHilbertC_dim_ge_two (z2OSKernelData β hβ) refSpatialPlaqChainZ2 hDiag hOff

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
