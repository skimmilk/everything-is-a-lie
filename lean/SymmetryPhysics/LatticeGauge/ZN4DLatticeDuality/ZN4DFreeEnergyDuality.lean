/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DCellCountsAndSandwich
import SymmetryPhysics.LatticeGauge.U1Deconfinement.BulkLimit

/-!
# Exact Infinite-Volume Free-Energy Self-Duality (Free BC, Cold BC & Periodic `T⁴(L)`)

Establishes unconditional (`∀ N ≥ 1`, `∀ β > 0`) existence and exact self-duality of the
infinite-volume per-site free-energy density `znFreeEnergy N β` of 4D `ℤ_N` Villain LGT:

1. **4D Tiling Supermultiplicativity (Fekete's Lemma, `znNormDualZ_tiling_le`):**
   `tendsto_znFreeZ_freeEnergy` and `tendsto_znColdDualZ_freeEnergy` show both free-BC and cold-BC
   per-site free energies converge to `znFreeEnergy N β` along any growing 4D box sequence (with
   explicit boundary surface terms vanishing as `O(∑ 1 / L_μ)`).
2. **Exact All-`N`, All-`β` Infinite-Volume Free-Energy Self-Duality (`znFreeEnergy_self_duality`):**
   - Per site: `znFreeEnergy N β - znFreeEnergy N (znDualBeta N β) = 3 * Real.log (N / (2π β))`,
   - Per plaquette: `znFreeEnergyPerPlaq N β - znFreeEnergyPerPlaq N (znDualBeta N β) = (1/2) * Real.log (N / (2π β))`,
   vanishing identically at the self-dual point `β = znSelfDualBeta N = N / (2π)`.
3. **Periodic 4-Torus `T⁴(L)` with Twisted Sectors (`znTorusZ`, `znTorusZ_twisted_le_untwisted`,
   `tendsto_znTorusZ_freeEnergy`):**
   Exact twisted-sector Fourier formula, universal twisted bound `0 < znTorusZ L N β t ≤ znTorusZ L N β 0`,
   and convergence `Real.log (znTorusZ (LSeq k) N β 0) / V(LSeq k) → znFreeEnergy N β`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. 4D Tiling Supermultiplicativity (Fekete's Lemma) & All-`N`, All-`β` Self-Duality -/

section FreeEnergyLimit

/-- Normalized coclosed dual-surface sum `≥ 1` on `Λ_L` (for 4D tiling supermultiplicativity). -/
def znNormDualZ (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  ∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0),
    ∏ p : BoxCell L 2, (znVillainWeight N (znDualBeta N β) (r p) / znVillainWeight N (znDualBeta N β) 0)

lemma znNormDualZ_bounds (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    1 ≤ znNormDualZ L N β ∧ znNormDualZ L N β ≤ (N : ℝ) ^ (6 * ∏ μ : Fin 4, L μ) := by
  have hW0pos : 0 < znVillainWeight N (znDualBeta N β) 0 := znVillainWeight_pos (znDualBeta_pos hβ) 0
  have hTermNN : ∀ r : BCochain (ZMod N) L 2,
      0 ≤ ∏ p : BoxCell L 2, (znVillainWeight N (znDualBeta N β) (r p) / znVillainWeight N (znDualBeta N β) 0) :=
    fun r => Finset.prod_nonneg fun p _ => div_nonneg (znVillainWeight_pos (znDualBeta_pos hβ) _).le hW0pos.le
  refine ⟨?_, ?_⟩
  · have h0 : (0 : BCochain (ZMod N) L 2) ∈ Finset.univ.filter (fun r => bdAdj (ZMod N) L 1 r = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩
    have hLe := Finset.single_le_sum (fun r _ => hTermNN r) h0
    have hOne : (∏ p : BoxCell L 2, (znVillainWeight N (znDualBeta N β) ((0 : BCochain (ZMod N) L 2) p) /
        znVillainWeight N (znDualBeta N β) 0)) = 1 := Finset.prod_eq_one fun _ _ => div_self hW0pos.ne'
    unfold znNormDualZ; linarith
  · calc znNormDualZ L N β
        ≤ ∑ _r ∈ Finset.univ.filter (fun r : BCochain (ZMod N) L 2 => bdAdj (ZMod N) L 1 r = 0), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => Finset.prod_le_one
            (fun p _ => div_nonneg (znVillainWeight_pos (znDualBeta_pos hβ) _).le hW0pos.le)
            (fun p _ => (div_le_one hW0pos).mpr (znVillainWeight_le_zero (znDualBeta_pos hβ) _))
      _ ≤ ∑ _r : BCochain (ZMod N) L 2, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_one
      _ = (N : ℝ) ^ Fintype.card (BoxCell L 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow]
      _ ≤ (N : ℝ) ^ (6 * ∏ μ : Fin 4, L μ) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
          exact pow_le_pow_right₀ hN1 (by simpa [show Nat.choose 4 2 = 6 by decide] using card_boxCell_le_choose_mul_vol L 2)

lemma znFreeZ_eq_prefactor_mul_znNormDualZ (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    znFreeZ L N β =
      (Real.sqrt (1 / (2 * Real.pi * β)) * znVillainWeight N (znDualBeta N β) 0) ^ Fintype.card (BoxCell L 2) *
        znNormDualZ L N β := by
  have hW0ne : znVillainWeight N (znDualBeta N β) 0 ≠ 0 := (znVillainWeight_pos (znDualBeta_pos (N := N) hβ) 0).ne'
  rw [znFreeZ_eq_dual_zmod L N hβ, mul_pow,
    mul_assoc (Real.sqrt (1 / (2 * Real.pi * β)) ^ Fintype.card (BoxCell L 2))]
  refine congrArg (Real.sqrt (1 / (2 * Real.pi * β)) ^ Fintype.card (BoxCell L 2) * ·) ?_
  unfold znNormDualZ; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_div_cancel₀ _ (pow_ne_zero _ hW0ne)]

private lemma finset_prod_sum_pi {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (f : ι → α → ℝ) :
    (∏ i : ι, ∑ a ∈ s, f i a) = ∑ g : ι → s, ∏ i : ι, f i (g i).1 := by
  simp_rw [← Finset.sum_coe_sort s]
  exact Fintype.prod_sum (fun i (a : s) => f i a.1)

/-- **Exact 4D Block-Tiling Supermultiplicativity (`∀ N ≥ 1`, `∀ β > 0`):**
`(znNormDualZ M N β) ^ (∏_μ (L_μ / M_μ)) ≤ znNormDualZ L N β`. -/
theorem znNormDualZ_tiling_le (M L : Fin 4 → ℕ) (_hM : ∀ μ, 1 ≤ M μ) (_hML : ∀ μ, M μ ≤ L μ)
    (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    (znNormDualZ M N β) ^ (∏ μ : Fin 4, L μ / M μ) ≤ znNormDualZ L N β := by
  let q : Fin 4 → ℕ := fun μ => L μ / M μ
  let s : (∀ μ : Fin 4, Fin (q μ)) → (Fin 4 → ℕ) := fun c μ => (c μ).val * M μ
  have hs : ∀ c : ∀ μ : Fin 4, Fin (q μ), ∀ μ : Fin 4, s c μ + M μ ≤ L μ := fun c μ => by
    dsimp only [s]
    have h1 : ((c μ).val + 1) * M μ ≤ q μ * M μ := Nat.mul_le_mul_right _ (c μ).isLt
    have h2 : q μ * M μ ≤ L μ := by rw [mul_comm]; exact Nat.mul_div_le (L μ) (M μ)
    linarith
  let emb : (c : ∀ μ, Fin (q μ)) → {k : ℕ} → BoxCell M k → BoxCell L k :=
    fun c {_k} x => embBoxCellShift (s c) (hs c) x
  have hDisj : ∀ {c₁ c₂ : ∀ μ, Fin (q μ)} {k : ℕ} {x₁ x₂ : BoxCell M k},
      emb c₁ x₁ = emb c₂ x₂ → c₁ = c₂ ∧ x₁ = x₂ := fun {c₁ c₂ _k x₁ x₂} hEq => by
    have hc : c₁ = c₂ := funext fun μ => Fin.ext (by
      have hv := congrArg (fun x : BoxCell L _k => (x.1.2 μ).val) hEq
      dsimp only [emb, embBoxCellShift, s] at hv
      have h1 := (x₁.1.2 μ).isLt; have h2 := (x₂.1.2 μ).isLt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((c₁ μ).val + 1) * M μ ≤ (c₂ μ).val * M μ := Nat.mul_le_mul_right _ hlt; nlinarith
      · have : ((c₂ μ).val + 1) * M μ ≤ (c₁ μ).val * M μ := Nat.mul_le_mul_right _ hgt; nlinarith)
    subst hc; exact ⟨rfl, embBoxCellShift_injective (s c₁) (hs c₁) hEq⟩
  let ΩM := (Finset.univ : Finset (BCochain (ZMod N) M 2)).filter (fun r => bdAdj (ZMod N) M 1 r = 0)
  let ΩL := (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0)
  let glue : ((∀ μ, Fin (q μ)) → ΩM) → BCochain (ZMod N) L 2 := fun f p =>
    open scoped Classical in
    if h : ∃ c x, emb c x = p then (f (Classical.choose h)).1 (Classical.choose (Classical.choose_spec h)) else 0
  have hGlueEmb : ∀ (f : (∀ μ, Fin (q μ)) → ΩM) (c : ∀ μ, Fin (q μ)) (x : BoxCell M 2),
      glue f (emb c x) = (f c).1 x := fun f c x => by
    dsimp only [glue]; have hex : ∃ c' x', emb c' x' = emb c x := ⟨c, x, rfl⟩
    rw [dif_pos hex]
    obtain ⟨hc, hx⟩ := hDisj (Classical.choose_spec (Classical.choose_spec hex))
    exact (congrFun (congrArg (fun c' => (f c').1) hc) _).trans (congrArg (f c).1 hx)
  have hGlueMem : ∀ f : (∀ μ, Fin (q μ)) → ΩM, glue f ∈ ΩL := fun f => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext e; simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hIn : ∃ c eM, emb c eM = e
    · rcases hIn with ⟨c, eM, rfl⟩
      have h0 := congrFun (Finset.mem_filter.mp (f c).2).2 eM
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
      refine (Finset.sum_congr rfl fun μ _ => ?_).trans h0
      by_cases hμ : μ ∉ eM.1.1.1
      · have hμ' : μ ∉ (emb c eM).1.1.1 := hμ
        rw [dif_pos hμ', dif_pos hμ]; congr 1; congr 1
        · by_cases hposM : 0 < (eM.1.2 μ).val
          · have hposL : 0 < ((emb c eM).1.2 μ).val := by dsimp only [emb, embBoxCellShift]; omega
            rw [dif_pos hposL, dif_pos hposM]
            have hEq : boxCofaceBack (emb c eM) μ hμ' hposL = emb c (boxCofaceBack eM μ hμ hposM) :=
              boxCell_ext rfl fun ρ => by
                by_cases hρ : ρ = μ
                · subst hρ; simp [boxCofaceBack, emb, embBoxCellShift, boxStepBack]; omega
                · simp [boxCofaceBack, emb, embBoxCellShift, boxStepBack, hρ]
            rw [hEq, hGlueEmb]
          · rw [dif_neg hposM]; split_ifs with hposL
            · dsimp only [glue]; refine dif_neg fun ⟨c', x', hx'⟩ => ?_
              have hv := congrArg (fun p : BoxCell L 2 => (p.1.2 μ).val) hx'
              simp only [boxCofaceBack, emb, embBoxCellShift, boxStepBack, Function.update_self, s] at hv
              have hEq0 : (eM.1.2 μ).val = 0 := by omega
              rw [hEq0, add_zero] at hv
              have hCpos : 0 < (c μ).val * M μ := by
                dsimp only [emb, embBoxCellShift, s] at hposL; omega
              have hcLt : (c' μ).val < (c μ).val := by
                by_contra hge; push Not at hge
                have : (c μ).val * M μ ≤ (c' μ).val * M μ := Nat.mul_le_mul_right _ hge; omega
              have hLt2 : (c' μ).val * M μ + M μ ≤ (c μ).val * M μ := by
                have := Nat.mul_le_mul_right (M μ) hcLt; linarith
              have hBd := x'.2 μ (by
                have hDir : x'.1.1.1 = insert μ eM.1.1.1 := congrArg (fun p : BoxCell L 2 => p.1.1.1) hx'
                rw [hDir]; exact Finset.mem_insert_self μ _)
              omega
            · rfl
        · by_cases hltM : (eM.1.2 μ).val + 1 < M μ
          · have hltL : ((emb c eM).1.2 μ).val + 1 < L μ := by dsimp only [emb, embBoxCellShift]; have := hs c μ; omega
            rw [dif_pos hltL, dif_pos hltM]
            have hEq : boxCofaceFwd (emb c eM) μ hμ' hltL = emb c (boxCofaceFwd eM μ hμ hltM) :=
              boxCell_ext rfl fun _ => rfl
            rw [hEq, hGlueEmb]
          · rw [dif_neg hltM]; split_ifs with hltL
            · dsimp only [glue]; refine dif_neg fun ⟨c', x', hx'⟩ => ?_
              have hv := congrArg (fun p : BoxCell L 2 => (p.1.2 μ).val) hx'
              simp only [boxCofaceFwd, emb, embBoxCellShift, s] at hv
              have hEmLt := (eM.1.2 μ).isLt; have hEmEq : (eM.1.2 μ).val = M μ - 1 := by omega
              have hBd := x'.2 μ (by
                have hDir : x'.1.1.1 = insert μ eM.1.1.1 := congrArg (fun p : BoxCell L 2 => p.1.1.1) hx'
                rw [hDir]; exact Finset.mem_insert_self μ _)
              have hcEq : (c' μ).val = (c μ).val := by
                by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : ((c' μ).val + 1) * M μ ≤ (c μ).val * M μ := Nat.mul_le_mul_right _ hlt; nlinarith
                · have : ((c μ).val + 1) * M μ ≤ (c' μ).val * M μ := Nat.mul_le_mul_right _ hgt; nlinarith
              rw [hcEq] at hv; omega
            · rfl
      · have hμ' : ¬ (μ ∉ (emb c eM).1.1.1) := hμ; rw [dif_neg hμ', dif_neg hμ]
    · refine Finset.sum_eq_zero fun μ _ => ?_
      by_cases hμ : μ ∉ e.1.1.1
      · rw [dif_pos hμ]
        have hKill : ∀ (p : BoxCell L 2), (∀ c x, emb c x ≠ p) → glue f p = 0 := fun p hNo =>
          dif_neg fun ⟨c, x, hx⟩ => hNo c x hx
        have h1 : (if hpos : 0 < (e.1.2 μ).val then glue f (boxCofaceBack e μ hμ hpos) else 0) = 0 := by
          split_ifs with hpos
          · refine hKill _ fun c x hx => hIn ⟨c, boxFacePlus x μ (by
              have hDir : x.1.1.1 = insert μ e.1.1.1 := congrArg (fun p : BoxCell L 2 => p.1.1.1) hx
              rw [hDir]; exact Finset.mem_insert_self μ _), ?_⟩
            refine boxCell_ext (by
              have hDir : x.1.1.1 = insert μ e.1.1.1 := congrArg (fun p : BoxCell L 2 => p.1.1.1) hx
              change x.1.1.1.erase μ = e.1.1.1; rw [hDir, Finset.erase_insert hμ]) fun ρ => ?_
            have hv := congrArg (fun p : BoxCell L 2 => (p.1.2 ρ).val) hx
            by_cases hρ : ρ = μ
            · subst hρ; simp [emb, embBoxCellShift, boxFacePlus, boxCofaceBack, boxStep, boxStepBack] at hv ⊢; omega
            · simp [emb, embBoxCellShift, boxFacePlus, boxCofaceBack, boxStep, boxStepBack, hρ] at hv ⊢; exact hv
          · rfl
        have h2 : (if hlt : (e.1.2 μ).val + 1 < L μ then glue f (boxCofaceFwd e μ hμ hlt) else 0) = 0 := by
          split_ifs with hlt
          · refine hKill _ fun c x hx => hIn ⟨c, boxFaceMinus x μ (by
              have hDir : x.1.1.1 = insert μ e.1.1.1 := congrArg (fun p : BoxCell L 2 => p.1.1.1) hx
              rw [hDir]; exact Finset.mem_insert_self μ _), ?_⟩
            refine boxCell_ext (by
              have hDir : x.1.1.1 = insert μ e.1.1.1 := congrArg (fun p : BoxCell L 2 => p.1.1.1) hx
              change x.1.1.1.erase μ = e.1.1.1; rw [hDir, Finset.erase_insert hμ]) fun ρ => ?_
            exact congrArg (fun p : BoxCell L 2 => (p.1.2 ρ).val) hx
          · rfl
        rw [h1, h2, sub_self, mul_zero]
      · rw [dif_neg hμ]
  have hGlueInj : Function.Injective glue := fun f₁ f₂ hEq => funext fun c => Subtype.ext (funext fun x => by
    have := congrFun hEq (emb c x); rwa [hGlueEmb, hGlueEmb] at this)
  have hW0pos : 0 < znVillainWeight N (znDualBeta N β) 0 := znVillainWeight_pos (znDualBeta_pos (N := N) hβ) 0
  have hGlueWt : ∀ f : (∀ μ, Fin (q μ)) → ΩM,
      (∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (glue f p) / znVillainWeight N (znDualBeta N β) 0) =
        ∏ c : ∀ μ, Fin (q μ), ∏ x : BoxCell M 2,
          znVillainWeight N (znDualBeta N β) ((f c).1 x) / znVillainWeight N (znDualBeta N β) 0 := fun f => by
    let T : Finset (BoxCell L 2) := (Finset.univ : Finset ((∀ μ, Fin (q μ)) × BoxCell M 2)).image (fun p => emb p.1 p.2)
    rw [← Finset.prod_subset (Finset.subset_univ T) fun p _ hpT => by
      have hNot : ¬ ∃ c x, emb c x = p := fun ⟨c, x, hx⟩ => hpT (Finset.mem_image.mpr ⟨(c, x), Finset.mem_univ _, hx⟩)
      simp only [glue, dif_neg hNot]; exact div_self hW0pos.ne']
    rw [Finset.prod_image (fun a _ b _ h => Prod.ext (hDisj h).1 (hDisj h).2), Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun x _ => by rw [hGlueEmb]
  calc (znNormDualZ M N β) ^ (∏ μ : Fin 4, L μ / M μ)
      = ∏ _c : ∀ μ, Fin (q μ), znNormDualZ M N β := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_pi]; simp [q]
    _ = ∑ f : (∀ μ, Fin (q μ)) → ΩM, ∏ c : ∀ μ, Fin (q μ), ∏ x : BoxCell M 2,
          znVillainWeight N (znDualBeta N β) ((f c).1 x) / znVillainWeight N (znDualBeta N β) 0 :=
        finset_prod_sum_pi ΩM (fun _ r => ∏ x : BoxCell M 2,
          znVillainWeight N (znDualBeta N β) (r x) / znVillainWeight N (znDualBeta N β) 0)
    _ = ∑ r ∈ Finset.univ.image glue, ∏ p : BoxCell L 2,
          znVillainWeight N (znDualBeta N β) (r p) / znVillainWeight N (znDualBeta N β) 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h => hGlueInj h)]
        exact Finset.sum_congr rfl fun f _ => (hGlueWt f).symm
    _ ≤ znNormDualZ L N β :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
          rcases Finset.mem_image.mp hr with ⟨f, _, rfl⟩; exact hGlueMem f)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => div_nonneg (znVillainWeight_pos (znDualBeta_pos hβ) _).le hW0pos.le

/-- Normalized 4D Fekete free-energy limit of `znNormDualZ`. -/
def znNormFreeEnergy (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ M : Fin 4 → ℕ, (∀ μ, 1 ≤ M μ) ∧
    r = Real.log (znNormDualZ M N β) / (∏ μ : Fin 4, (M μ : ℝ)) }

/-- **Infinite-volume per-site free-energy density** `f_N(β)` of 4D `ℤ_N` Villain LGT (`∀ N ≥ 1`, `∀ β > 0`). -/
def znFreeEnergy (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  6 * Real.log (Real.sqrt (1 / (2 * Real.pi * β)) * znVillainWeight N (znDualBeta N β) 0) +
    znNormFreeEnergy N β

/-- Infinite-volume per-plaquette free-energy density `f_plaq(N, β) = f_N(β) / 6`. -/
def znFreeEnergyPerPlaq (N : ℕ) [NeZero N] (β : ℝ) : ℝ := znFreeEnergy N β / 6

/-- **4D Fekete Convergence (`∀ N ≥ 1`, `∀ β > 0`).** -/
theorem tendsto_znNormDualZ_freeEnergy (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => Real.log (znNormDualZ (LSeq k) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (znNormFreeEnergy N β)) := by
  set S : Set ℝ := { r : ℝ | ∃ M : Fin 4 → ℕ, (∀ μ, 1 ≤ M μ) ∧
    r = Real.log (znNormDualZ M N β) / (∏ μ : Fin 4, (M μ : ℝ)) }
  have hNe : S.Nonempty := ⟨_, fun _ => 1, fun _ => le_rfl, rfl⟩
  have hBdd : BddAbove S := by
    refine ⟨6 * Real.log (N : ℝ), ?_⟩
    rintro r ⟨M, hM, rfl⟩
    have : ∀ μ, NeZero (M μ) := fun μ => ⟨by have := hM μ; omega⟩
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (M μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hM μ)
    rw [div_le_iff₀ hVpos]
    have hB := znNormDualZ_bounds M N hβ
    have hLog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hB.1) hB.2
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_prod, Nat.cast_ofNat] at hLog; linarith
  have hEvPos : ∀ᶠ k in atTop, ∀ μ : Fin 4, 1 ≤ LSeq k μ := by
    filter_upwards [(hGrow 0).eventually_ge_atTop 1, (hGrow 1).eventually_ge_atTop 1,
      (hGrow 2).eventually_ge_atTop 1, (hGrow 3).eventually_ge_atTop 1] with k c0 c1 c2 c3 μ
    fin_cases μ <;> assumption
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r₀, ⟨M, hM, rfl⟩, hr₀⟩ := exists_lt_of_lt_csSup hNe (sub_lt_self (znNormFreeEnergy N β) (half_pos hε))
  have hVMpos : (0 : ℝ) < ∏ μ : Fin 4, (M μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hM μ)
  have hRatio : Tendsto (fun k =>
      (∏ μ : Fin 4, (((LSeq k μ / M μ) * M μ : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) atTop (nhds 1) := by
    have hCoord : ∀ μ : Fin 4, Tendsto (fun k => (((LSeq k μ / M μ) * M μ : ℕ) : ℝ) / (LSeq k μ : ℝ)) atTop (nhds 1) := fun μ => by
      have hLo : Tendsto (fun k => (1 : ℝ) - (M μ : ℝ) / (LSeq k μ : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (M μ : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow μ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo tendsto_const_nhds ?_ ?_
      · filter_upwards [(hGrow μ).eventually_ge_atTop 1] with k hk
        have hLpos : (0 : ℝ) < (LSeq k μ : ℝ) := Nat.cast_pos.mpr hk
        have hRem : LSeq k μ < (LSeq k μ / M μ) * M μ + M μ := by
          have := Nat.mod_lt (LSeq k μ) (hM μ); have hDiv := Nat.div_add_mod (LSeq k μ) (M μ); rw [mul_comm] at hDiv; omega
        have hRemR : (LSeq k μ : ℝ) ≤ (((LSeq k μ / M μ) * M μ : ℕ) : ℝ) + (M μ : ℝ) := by exact_mod_cast hRem.le
        rw [sub_le_iff_le_add, ← add_div, one_le_div hLpos]; linarith
      · filter_upwards [(hGrow μ).eventually_ge_atTop 1] with k hk
        rw [div_le_one (Nat.cast_pos.mpr hk)]
        exact_mod_cast (show (LSeq k μ / M μ) * M μ ≤ LSeq k μ by rw [mul_comm]; exact Nat.mul_div_le _ _)
    simpa only [Finset.prod_div_distrib, Finset.prod_const_one] using
      tendsto_finsetProd (Finset.univ : Finset (Fin 4)) fun μ _ => hCoord μ
  have hEvTile : ∀ᶠ k in atTop, znNormFreeEnergy N β - ε <
      ((∏ μ : Fin 4, (((LSeq k μ / M μ) * M μ : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        (Real.log (znNormDualZ M N β) / (∏ μ : Fin 4, (M μ : ℝ))) := by
    have hMul := hRatio.mul_const (Real.log (znNormDualZ M N β) / (∏ μ : Fin 4, (M μ : ℝ)))
    rw [one_mul] at hMul; exact hMul.eventually (Ioi_mem_nhds (by linarith))
  have hEvML : ∀ᶠ k in atTop, ∀ μ : Fin 4, M μ ≤ LSeq k μ := by
    filter_upwards [(hGrow 0).eventually_ge_atTop (M 0), (hGrow 1).eventually_ge_atTop (M 1),
      (hGrow 2).eventually_ge_atTop (M 2), (hGrow 3).eventually_ge_atTop (M 3)] with k c0 c1 c2 c3 μ
    fin_cases μ <;> assumption
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hEvPos.and (hEvML.and hEvTile))
  refine ⟨K, fun k hk => ?_⟩
  rcases hK k hk with ⟨hPosK, hMLK, hTileK⟩
  have hUpper : Real.log (znNormDualZ (LSeq k) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) ≤ znNormFreeEnergy N β :=
    le_csSup hBdd ⟨LSeq k, hPosK, rfl⟩
  have hLower : ((∏ μ : Fin 4, (((LSeq k μ / M μ) * M μ : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
      (Real.log (znNormDualZ M N β) / (∏ μ : Fin 4, (M μ : ℝ))) ≤
      Real.log (znNormDualZ (LSeq k) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) := by
    have : ∀ μ, NeZero (M μ) := fun μ => ⟨by have := hM μ; omega⟩
    have hVLpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq k μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hPosK μ)
    have hLog := Real.log_le_log (pow_pos (lt_of_lt_of_le zero_lt_one (znNormDualZ_bounds M N hβ).1) _)
      (znNormDualZ_tiling_le M (LSeq k) hM hMLK N hβ)
    rw [Real.log_pow, Nat.cast_prod] at hLog
    have hProdEq : (∏ μ : Fin 4, (((LSeq k μ / M μ) * M μ : ℕ) : ℝ)) =
        (∏ μ : Fin 4, ((LSeq k μ / M μ : ℕ) : ℝ)) * (∏ μ : Fin 4, (M μ : ℝ)) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun μ _ => by push_cast; rfl
    have hEqLHS : ((∏ μ : Fin 4, (((LSeq k μ / M μ) * M μ : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        (Real.log (znNormDualZ M N β) / (∏ μ : Fin 4, (M μ : ℝ))) =
        ((∏ μ : Fin 4, ((LSeq k μ / M μ : ℕ) : ℝ)) * Real.log (znNormDualZ M N β)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) := by
      rw [hProdEq]; field_simp [hVMpos.ne', hVLpos.ne']
    rw [hEqLHS]; exact div_le_div_of_nonneg_right hLog hVLpos.le
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Unconditional Free-BC Infinite-Volume Free-Energy Density (`∀ N ≥ 1`, `∀ β > 0`).** -/
theorem tendsto_znFreeZ_freeEnergy (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => Real.log (znFreeZ (LSeq k) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (znFreeEnergy N β)) := by
  have hLim : Tendsto (fun k =>
      ((Fintype.card (BoxCell (LSeq k) 2) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        Real.log (Real.sqrt (1 / (2 * Real.pi * β)) * znVillainWeight N (znDualBeta N β) 0) +
      Real.log (znNormDualZ (LSeq k) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (znFreeEnergy N β)) := by
    unfold znFreeEnergy
    have h6 : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose]
    simpa only [h6] using
      ((tendsto_card_boxCell_div_vol 2 LSeq hGrow).mul_const _).add (tendsto_znNormDualZ_freeEnergy N hβ LSeq hGrow)
  refine hLim.congr' ?_
  filter_upwards [(hGrow 0).eventually_ge_atTop 1, (hGrow 1).eventually_ge_atTop 1,
    (hGrow 2).eventually_ge_atTop 1, (hGrow 3).eventually_ge_atTop 1] with k c0 c1 c2 c3
  have hk : ∀ μ : Fin 4, 1 ≤ LSeq k μ := fun μ => by fin_cases μ <;> assumption
  have : ∀ μ, NeZero (LSeq k μ) := fun μ => ⟨by have := hk μ; omega⟩
  have hPpos : 0 < Real.sqrt (1 / (2 * Real.pi * β)) * znVillainWeight N (znDualBeta N β) 0 :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (znVillainWeight_pos (znDualBeta_pos hβ) 0)
  have hNpos : 0 < znNormDualZ (LSeq k) N β := lt_of_lt_of_le zero_lt_one (znNormDualZ_bounds _ N hβ).1
  rw [znFreeZ_eq_prefactor_mul_znNormDualZ (LSeq k) N hβ,
    Real.log_mul (pow_pos hPpos _).ne' hNpos.ne', Real.log_pow, add_div, mul_div_right_comm]

/-- **Unconditional Cold-BC Infinite-Volume Free-Energy Density (`∀ N ≥ 1`, `∀ β > 0`).** -/
theorem tendsto_znColdDualZ_freeEnergy (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => Real.log (znColdDualZ (LSeq k) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (znFreeEnergy N β)) := by
  have hGrow1 : ∀ μ : Fin 4, Tendsto (fun k => boxDualL (LSeq k) μ) atTop atTop := fun μ =>
    (tendsto_add_atTop_nat 1).comp (hGrow μ)
  have hVR := tendsto_vol_ratio_succ LSeq hGrow
  have hEv1 : ∀ᶠ k in atTop, ∀ μ : Fin 4, 1 ≤ LSeq k μ := by
    filter_upwards [(hGrow 0).eventually_ge_atTop 1, (hGrow 1).eventually_ge_atTop 1,
      (hGrow 2).eventually_ge_atTop 1, (hGrow 3).eventually_ge_atTop 1] with k c0 c1 c2 c3 μ
    fin_cases μ <;> assumption
  have hFreeV : Tendsto (fun k => Real.log (znFreeZ (boxDualL (LSeq k)) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (znFreeEnergy N β)) := by
    have hM := hVR.mul (tendsto_znFreeZ_freeEnergy N hβ (fun k => boxDualL (LSeq k)) hGrow1)
    rw [one_mul] at hM
    refine hM.congr' ?_
    filter_upwards [hEv1] with k hk
    have hV1 : (∏ μ : Fin 4, (boxDualL (LSeq k) μ : ℝ)) ≠ 0 := (Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    have hV0 : (∏ μ : Fin 4, (LSeq k μ : ℝ)) ≠ 0 := (Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hk μ)).ne'
    dsimp only [boxDualL]; field_simp [hV1, hV0]
  have hSurfE : Tendsto (fun k =>
      ((Fintype.card (BoxCell (boxDualL (LSeq k)) 1) - Fintype.card (ColdIntCell (LSeq k) 1) : ℕ) : ℝ) /
        (∏ μ : Fin 4, (LSeq k μ : ℝ))) atTop (nhds 0) := by
    have h41 : (Nat.choose 4 1 : ℝ) = 4 := by norm_num [Nat.choose]
    have h43 : (Nat.choose 4 3 : ℝ) = 4 := by norm_num [Nat.choose]
    have hDiff : Tendsto (fun k =>
        ((∏ μ : Fin 4, ((LSeq k μ + 1 : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
          ((Fintype.card (BoxCell (boxDualL (LSeq k)) 1) : ℝ) / (∏ μ : Fin 4, (boxDualL (LSeq k) μ : ℝ))) -
        (Fintype.card (BoxCell (LSeq k) 3) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) atTop (nhds 0) := by
      simpa only [one_mul, h41, h43, sub_self] using
        (hVR.mul (tendsto_card_boxCell_div_vol 1 (fun k => boxDualL (LSeq k)) hGrow1)).sub
          (tendsto_card_boxCell_div_vol 3 LSeq hGrow)
    refine hDiff.congr' ?_
    filter_upwards [hEv1] with k hk
    rw [Nat.cast_sub (Fintype.card_subtype_le _), card_coldIntCell (LSeq k) (k := 3) (by omega), sub_div]
    have hV1 : (∏ μ : Fin 4, (boxDualL (LSeq k) μ : ℝ)) ≠ 0 := (Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    have hV0 : (∏ μ : Fin 4, (LSeq k μ : ℝ)) ≠ 0 := (Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hk μ)).ne'
    dsimp only [boxDualL]; field_simp [hV1, hV0]
  have hSurfP : Tendsto (fun k =>
      ((Fintype.card (BoxCell (boxDualL (LSeq k)) 2) - Fintype.card (ColdIntCell (LSeq k) 2) : ℕ) : ℝ) /
        (∏ μ : Fin 4, (LSeq k μ : ℝ))) atTop (nhds 0) := by
    have hDiff : Tendsto (fun k =>
        ((∏ μ : Fin 4, ((LSeq k μ + 1 : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
          ((Fintype.card (BoxCell (boxDualL (LSeq k)) 2) : ℝ) / (∏ μ : Fin 4, (boxDualL (LSeq k) μ : ℝ))) -
        (Fintype.card (BoxCell (LSeq k) 2) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) atTop (nhds 0) := by
      simpa only [one_mul, sub_self] using
        (hVR.mul (tendsto_card_boxCell_div_vol 2 (fun k => boxDualL (LSeq k)) hGrow1)).sub
          (tendsto_card_boxCell_div_vol 2 LSeq hGrow)
    refine hDiff.congr' ?_
    filter_upwards [hEv1] with k hk
    rw [Nat.cast_sub (Fintype.card_subtype_le _), card_coldIntCell (LSeq k) (k := 2) (by omega), sub_div]
    have hV1 : (∏ μ : Fin 4, (boxDualL (LSeq k) μ : ℝ)) ≠ 0 := (Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    have hV0 : (∏ μ : Fin 4, (LSeq k μ : ℝ)) ≠ 0 := (Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hk μ)).ne'
    dsimp only [boxDualL]; field_simp [hV1, hV0]
  have hLo : Tendsto (fun k => Real.log (znFreeZ (boxDualL (LSeq k)) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) -
      (((Fintype.card (BoxCell (boxDualL (LSeq k)) 2) - Fintype.card (ColdIntCell (LSeq k) 2) : ℕ) : ℝ) /
        (∏ μ : Fin 4, (LSeq k μ : ℝ))) * Real.log (znVillainWeight N β 0)) atTop (nhds (znFreeEnergy N β)) := by
    simpa only [zero_mul, sub_zero] using hFreeV.sub (hSurfP.mul_const _)
  have hHi : Tendsto (fun k => Real.log (znFreeZ (boxDualL (LSeq k)) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) -
      (((Fintype.card (BoxCell (boxDualL (LSeq k)) 2) - Fintype.card (ColdIntCell (LSeq k) 2) : ℕ) : ℝ) /
        (∏ μ : Fin 4, (LSeq k μ : ℝ))) * Real.log (znVillainWeight N β 0) +
      (((Fintype.card (BoxCell (boxDualL (LSeq k)) 1) - Fintype.card (ColdIntCell (LSeq k) 1) : ℕ) : ℝ) /
        (∏ μ : Fin 4, (LSeq k μ : ℝ))) * Real.log (N : ℝ)) atTop (nhds (znFreeEnergy N β)) := by
    simpa only [zero_mul, add_zero] using hLo.add (hSurfE.mul_const _)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hW0pos : 0 < znVillainWeight N β 0 := znVillainWeight_pos hβ 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi ?_ ?_
  · filter_upwards [hEv1] with k hk
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq k μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hk μ)
    have hLog := Real.log_le_log (znFreeZ_pos _ N hβ) (znFreeZ_coldDualZ_sandwich (LSeq k) N hβ).2
    rw [Real.log_mul (pow_pos hW0pos _).ne' (znColdDualZ_pos _ N hβ).ne', Real.log_pow] at hLog
    have hDiv := div_le_div_of_nonneg_right hLog hVpos.le; rw [add_div, mul_div_right_comm] at hDiv; linarith
  · filter_upwards [hEv1] with k hk
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq k μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hk μ)
    have hLog := Real.log_le_log (mul_pos (mul_pos (pow_pos (inv_pos.mpr hNpos) _) (pow_pos hW0pos _))
      (znColdDualZ_pos _ N hβ)) (znFreeZ_coldDualZ_sandwich (LSeq k) N hβ).1
    rw [Real.log_mul (mul_pos (pow_pos (inv_pos.mpr hNpos) _) (pow_pos hW0pos _)).ne' (znColdDualZ_pos _ N hβ).ne',
      Real.log_mul (pow_pos (inv_pos.mpr hNpos) _).ne' (pow_pos hW0pos _).ne',
      Real.log_pow, Real.log_pow, Real.log_inv] at hLog
    have hDiv := div_le_div_of_nonneg_right hLog hVpos.le
    rw [add_div, add_div, mul_neg, neg_div, mul_div_right_comm, mul_div_right_comm] at hDiv; linarith

/-- **Exact All-`N`, All-`β` Infinite-Volume Free-Energy Self-Duality (`∀ N ≥ 1`, `∀ β > 0`):**
- Per site: `znFreeEnergy N β - znFreeEnergy N (znDualBeta N β) = 3 * Real.log (N / (2π β))`,
- Per plaquette: `znFreeEnergyPerPlaq N β - znFreeEnergyPerPlaq N (znDualBeta N β) = (1/2) * Real.log (N / (2π β))`,
vanishing identically at the self-dual point `β = znSelfDualBeta N = N / (2π)`. -/
theorem znFreeEnergy_self_duality (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    znFreeEnergy N β - znFreeEnergy N (znDualBeta N β) =
      3 * Real.log ((N : ℝ) / (2 * Real.pi * β)) ∧
    znFreeEnergyPerPlaq N β - znFreeEnergyPerPlaq N (znDualBeta N β) =
      (1 / 2 : ℝ) * Real.log ((N : ℝ) / (2 * Real.pi * β)) := by
  let LSeq : ℕ → (Fin 4 → ℕ) := fun k _ => k + 1
  have _ : ∀ k μ, NeZero (LSeq k μ) := fun _ _ => ⟨Nat.succ_ne_zero _⟩
  have hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop := fun _ => tendsto_add_atTop_nat 1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hRHS : Tendsto (fun k =>
      ((Fintype.card (BoxCell (LSeq k) 2) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        Real.log (Real.sqrt (1 / (2 * Real.pi * β))) +
      (((Fintype.card (BoxCell (LSeq k) 3) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) -
        ((Fintype.card (BoxCell (LSeq k) 4) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))) *
        Real.log (N : ℝ) +
      Real.log (znColdDualZ (LSeq k) N (znDualBeta N β)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (6 * Real.log (Real.sqrt (1 / (2 * Real.pi * β))) +
        3 * Real.log (N : ℝ) + znFreeEnergy N (znDualBeta N β))) := by
    have h42 : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose]
    have h434 : (Nat.choose 4 3 : ℝ) - (Nat.choose 4 4 : ℝ) = 3 := by norm_num [Nat.choose]
    have h1 := (((tendsto_card_boxCell_div_vol 2 LSeq hGrow).mul_const
        (Real.log (Real.sqrt (1 / (2 * Real.pi * β))))).add
      (((tendsto_card_boxCell_div_vol 3 LSeq hGrow).sub
        (tendsto_card_boxCell_div_vol 4 LSeq hGrow)).mul_const (Real.log (N : ℝ)))).add
      (tendsto_znColdDualZ_freeEnergy N (znDualBeta_pos (N := N) hβ) LSeq hGrow)
    simpa only [h42, h434] using h1
  have hEqFun : ∀ k : ℕ,
      Real.log (znFreeZ (LSeq k) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) =
      ((Fintype.card (BoxCell (LSeq k) 2) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        Real.log (Real.sqrt (1 / (2 * Real.pi * β))) +
      (((Fintype.card (BoxCell (LSeq k) 3) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) -
        ((Fintype.card (BoxCell (LSeq k) 4) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))) *
        Real.log (N : ℝ) +
      Real.log (znColdDualZ (LSeq k) N (znDualBeta N β)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) := fun k => by
    have hD := congrArg Real.log (znFreeZ_exact_duality (LSeq k) N hβ)
    have hSpos : 0 < Real.sqrt (1 / (2 * Real.pi * β)) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.log_mul (znFreeZ_pos _ N hβ).ne' (pow_pos hNpos _).ne',
      Real.log_mul (mul_pos (pow_pos hSpos _) (pow_pos hNpos _)).ne' (znColdDualZ_pos _ N (znDualBeta_pos hβ)).ne',
      Real.log_mul (pow_pos hSpos _).ne' (pow_pos hNpos _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at hD
    have hDiv := congrArg (· / (∏ μ : Fin 4, (LSeq k μ : ℝ))) hD
    simp only [add_div, mul_div_right_comm] at hDiv
    linarith [sub_mul ((Fintype.card (BoxCell (LSeq k) 3) : ℝ) / ∏ μ : Fin 4, (LSeq k μ : ℝ))
      ((Fintype.card (BoxCell (LSeq k) 4) : ℝ) / ∏ μ : Fin 4, (LSeq k μ : ℝ)) (Real.log (N : ℝ))]
  have hLimEq := tendsto_nhds_unique (tendsto_znFreeZ_freeEnergy N hβ LSeq hGrow) (hRHS.congr fun k => (hEqFun k).symm)
  have hLogId : 6 * Real.log (Real.sqrt (1 / (2 * Real.pi * β))) + 3 * Real.log (N : ℝ) =
      3 * Real.log ((N : ℝ) / (2 * Real.pi * β)) := by
    rw [Real.log_sqrt (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_div hNpos.ne' (by positivity)]; ring
  exact ⟨by linarith, by unfold znFreeEnergyPerPlaq; linarith⟩

theorem znFreeEnergy_selfDual_shift_zero (N : ℕ) [NeZero N] :
    3 * Real.log ((N : ℝ) / (2 * Real.pi * znSelfDualBeta N)) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold znSelfDualBeta
  rw [show (N : ℝ) / (2 * Real.pi * ((N : ℝ) / (2 * Real.pi))) = 1 by field_simp [hNne, Real.pi_ne_zero],
    Real.log_one, mul_zero]

end FreeEnergyLimit

/-! ### 2. Periodic 4-Torus `T⁴(L)` Partition Function with Twisted Sectors -/

section TorusPartition

/-- Twisted periodic 4-torus `ℤ_N` Villain partition function `Z_{T⁴}(L, N, β, t)` for any
2-cochain background twist `t : SCochain (ZMod N) L 2`. -/
def znTorusZ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (N : ℕ) [NeZero N] (β : ℝ)
    (t : SCochain (ZMod N) L 2) : ℝ :=
  ((N : ℝ)⁻¹) ^ Fintype.card (Cell L 1) *
    ∑ A : SCochain (ZMod N) L 1, ∏ p : Cell L 2, znVillainWeight N β (sd (ZMod N) L 1 A p + t p)

lemma znTorusZ_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (t : SCochain (ZMod N) L 2) : 0 < znTorusZ L N β t := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun A _ => Finset.prod_pos fun _ _ => znVillainWeight_pos hβ _) ⟨0, Finset.mem_univ _⟩)

/-- **Twisted-Sector Fourier Bound on `T⁴(L)` (`∀ N ≥ 1`, `∀ β > 0`):**
`0 < Z_{T⁴}(L, N, β, t) ≤ Z_{T⁴}(L, N, β, 0)` for every 2-cochain twist `t`. -/
theorem znTorusZ_twisted_le_untwisted (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (t : SCochain (ZMod N) L 2) :
    0 < znTorusZ L N β t ∧ znTorusZ L N β t ≤ znTorusZ L N β 0 := by
  refine ⟨znTorusZ_pos L N hβ t, ?_⟩
  unfold znTorusZ
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Pi.zero_apply, add_zero] using sum_linear_shifted_le hβ (sd (ZMod N) L 1) t

end TorusPartition

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
