/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4BulkLimit

/-!
# Real Polymer Log-Ratio Bounds, Lexicographic Telescoping & 4D Plaquette Geometry

Foundational utilities for the Kotecký–Preiss infinite-volume free-energy density engine
(`PolymerFreeEnergyDensity.lean`):

1. **Real Partition Function Positivity & Log-Ratio Bounds:** Under `KoteckyPreissCond`, real
   polymer partition functions satisfy `0 < polymerZR incompat zR B` for every `B ⊆ Λ`, with
   `|log (Z(B \ T) / Z(B))| ≤ ∑ γ ∈ T, |zR γ| * exp (a γ)`, Lipschitz log stability, and
   embedding invariance (`polymerZR_map_eq`).
2. **Lexicographic Telescoping on `ℤ⁴`:** Translation-invariant lexicographic `LinearOrder`
   `SiteLex` on `SiteZ4 = Fin 4 → ℤ` and exact telescoping identity
   `Real.log (polymerZR Λ) = ∑ v ∈ V, localFreeEnergy Λ v`.
3. **4D Plaquette-to-Site Ratio & Dangling-Free Minimal Cluster Size:**
   - Exact plaquette count formula `card_plaq4D_eq_sum` and limit
     `|Plaq4D (L_k)| / ∏ ρ, L_k ρ → 6` (`tendsto_card_plaq4D_div_volume`).
   - Exact geometric lower bound `card_ge_six_of_no_dangling`: every nonempty `S : Finset PlaqZ4`
     with no dangling links (every link of every plaquette in `S` is shared by another plaquette
     in `S`) has at least 6 plaquettes (achieved by the 6-face boundary of an elementary 3-cube).
-/

namespace EverythingIsALie.LatticeGauge.LatticeFreeEnergy
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge.Z2D4Bulk EverythingIsALie.LatticeGauge.PolymerCluster Filter Topology
open scoped BigOperators

/-! ### 1. Real Polymer Partition Function, Strict Positivity & Log-Ratio Bounds -/

section RealPolymerZ
variable {P : Type*} [DecidableEq P] {incompat : P → P → Prop} [DecidableRel incompat]

/-- Real-valued polymer partition function for real polymer activities `zR : P → ℝ`. -/
def polymerZR (incompat : P → P → Prop) [DecidableRel incompat] (zR : P → ℝ) (Λ : Finset P) : ℝ :=
  ∑ Γ ∈ Λ.powerset.filter (IsCompatible incompat), ∏ γ ∈ Γ, zR γ

lemma polymerZR_ofReal (zR : P → ℝ) (Λ : Finset P) :
    ((polymerZR incompat zR Λ : ℝ) : ℂ) = polymerZ incompat (fun γ => (zR γ : ℂ)) Λ := by
  unfold polymerZR polymerZ; rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_prod _ _

lemma polymerZR_empty (zR : P → ℝ) : polymerZR incompat zR ∅ = 1 :=
  Complex.ofReal_injective (by rw [polymerZR_ofReal, polymerZ_empty, Complex.ofReal_one])

lemma polymerZR_eq_erase_add_mul_sdiff_closedNbhd
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (zR : P → ℝ) {Λ : Finset P} {γ₀ : P} (hγ₀ : γ₀ ∈ Λ) :
    polymerZR incompat zR Λ = polymerZR incompat zR (Λ.erase γ₀) +
      zR γ₀ * polymerZR incompat zR (Λ \ closedNbhd incompat Λ γ₀) :=
  Complex.ofReal_injective (by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, polymerZR_ofReal]
    exact polymerZ_eq_erase_add_mul_sdiff_closedNbhd hRefl hSymm (fun γ => (zR γ : ℂ)) hγ₀)

private lemma exp_neg_le_one_sub_mul_exp_neg' (x : ℝ) : Real.exp (-x) ≤ 1 - x * Real.exp (-x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h; linarith

lemma exp_sub_one_le_mul_exp_real (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

/-- Under `KoteckyPreissCond`, real-activity polymer partition functions are strictly positive on
every subset `B ⊆ Λ`, with exact two-sided single-polymer deletion bounds. -/
theorem polymerZR_pos_and_erase_bounds
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {zR : P → ℝ} {a : P → ℝ} {Λ : Finset P}
    (hKP : KoteckyPreissCond incompat (fun γ => (zR γ : ℂ)) a Λ) :
    ∀ B ⊆ Λ, 0 < polymerZR incompat zR B ∧
      ∀ γ₀ ∈ B, Real.exp (-(|zR γ₀| * Real.exp (a γ₀))) ≤ polymerZR incompat zR (B.erase γ₀) / polymerZR incompat zR B ∧
        polymerZR incompat zR (B.erase γ₀) / polymerZR incompat zR B ≤ Real.exp (|zR γ₀| * Real.exp (a γ₀)) := by
  suffices h : ∀ n : ℕ, ∀ B : Finset P, B.card = n → KoteckyPreissCond incompat (fun γ => (zR γ : ℂ)) a B →
      0 < polymerZR incompat zR B ∧ ∀ γ₀ ∈ B,
        Real.exp (-(|zR γ₀| * Real.exp (a γ₀))) ≤ polymerZR incompat zR (B.erase γ₀) / polymerZR incompat zR B ∧
        polymerZR incompat zR (B.erase γ₀) / polymerZR incompat zR B ≤ Real.exp (|zR γ₀| * Real.exp (a γ₀)) from
    fun B hBΛ => h B.card B rfl (hKP.mono hBΛ)
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hCard hKPB
    by_cases hEmp : B = ∅
    · subst hEmp; exact ⟨by rw [polymerZR_empty]; exact zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · have hStep : ∀ γ₀ ∈ B, 0 < polymerZR incompat zR B ∧
          Real.exp (-(|zR γ₀| * Real.exp (a γ₀))) ≤ polymerZR incompat zR (B.erase γ₀) / polymerZR incompat zR B ∧
          polymerZR incompat zR (B.erase γ₀) / polymerZR incompat zR B ≤ Real.exp (|zR γ₀| * Real.exp (a γ₀)) := fun γ₀ hγ₀ => by
        set B' := B.erase γ₀; set N := closedNbhd incompat B γ₀
        have hB'pos := (ih B'.card (by rw [← hCard]; exact Finset.card_erase_lt_of_mem hγ₀) B' rfl
          (hKPB.mono (Finset.erase_subset γ₀ B))).1
        set x : ℝ := |zR γ₀| * Real.exp (a γ₀); set y : ℝ := ∑ γ ∈ N.erase γ₀, |zR γ| * Real.exp (a γ)
        have hBN_eq : B \ N = B' \ (N.erase γ₀) := by
          ext u; simp only [B', N, Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨huB, huN⟩ => ⟨⟨fun h => huN (h.symm ▸ mem_closedNbhd_self hRefl hγ₀), huB⟩, fun h => huN h.2⟩,
            fun ⟨⟨hne, huB⟩, hnot⟩ => ⟨huB, fun huN => hnot ⟨hne, huN⟩⟩⟩
        have hSubN' : N.erase γ₀ ⊆ B' := fun u hu =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, closedNbhd_subset B γ₀ (Finset.mem_erase.mp hu).2⟩
        have hRatioY : |polymerZR incompat zR (B \ N) / polymerZR incompat zR B'| ≤ Real.exp y := by
          have hC := polymerZ_sdiff_ratio_le hRefl hSymm (hKPB.mono (Finset.erase_subset γ₀ B)) hSubN'
          rw [← hBN_eq, ← polymerZR_ofReal, ← polymerZR_ofReal, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs] at hC
          exact hC.trans_eq (congrArg Real.exp (Finset.sum_congr rfl fun γ _ => by rw [Complex.norm_real, Real.norm_eq_abs]))
        have hxy : x + y ≤ a γ₀ := by
          have h2 : ∑ γ ∈ N, |zR γ| * Real.exp (a γ) ≤ a γ₀ :=
            (Finset.sum_congr rfl fun γ _ => by rw [Complex.norm_real, Real.norm_eq_abs]).symm.trans_le (hKPB.2 γ₀ hγ₀)
          rwa [← Finset.add_sum_erase N (fun γ => |zR γ| * Real.exp (a γ)) (mem_closedNbhd_self hRefl hγ₀)] at h2
        set w : ℝ := zR γ₀ * (polymerZR incompat zR (B \ N) / polymerZR incompat zR B')
        have hw_le : |w| ≤ x * Real.exp (-x) :=
          calc |w| = |zR γ₀| * |polymerZR incompat zR (B \ N) / polymerZR incompat zR B'| := abs_mul _ _
            _ ≤ |zR γ₀| * Real.exp y := mul_le_mul_of_nonneg_left hRatioY (abs_nonneg _)
            _ = x * Real.exp (y - a γ₀) := by simp only [x]; rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
            _ ≤ x * Real.exp (-x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
        have hRatioEq : polymerZR incompat zR B / polymerZR incompat zR B' = 1 + w := by
          rw [polymerZR_eq_erase_add_mul_sdiff_closedNbhd hRefl hSymm zR hγ₀, add_div, div_self hB'pos.ne', mul_div_assoc]
        have hLow : Real.exp (-x) ≤ 1 + w := by linarith [neg_abs_le w, exp_neg_le_one_sub_mul_exp_neg' x]
        have hUp : 1 + w ≤ Real.exp x := by
          have hx0 : 0 ≤ x := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
          have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith [le_abs_self w, Real.add_one_le_exp x]
        have hBpos : 0 < polymerZR incompat zR B := by
          have := mul_pos (lt_of_lt_of_le (Real.exp_pos (-x)) (hRatioEq ▸ hLow)) hB'pos
          rwa [div_mul_cancel₀ _ hB'pos.ne'] at this
        have hInv : polymerZR incompat zR B' / polymerZR incompat zR B = (1 + w)⁻¹ := by rw [← hRatioEq, inv_div]
        refine ⟨hBpos, ?_, ?_⟩
        · rw [hInv, Real.exp_neg]; exact inv_anti₀ (lt_of_lt_of_le (Real.exp_pos (-x)) hLow) hUp
        · rw [hInv, show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv]]; exact inv_anti₀ (Real.exp_pos (-x)) hLow
      obtain ⟨γ₁, hγ₁⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      exact ⟨(hStep γ₁ hγ₁).1, fun γ₀ hγ₀ => (hStep γ₀ hγ₀).2⟩

/-- Two-sided multi-polymer deletion ratio bounds for real-activity polymer systems. -/
theorem polymerZR_sdiff_ratio_bounds
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {zR : P → ℝ} {a : P → ℝ} {Λ T : Finset P}
    (hKP : KoteckyPreissCond incompat (fun γ => (zR γ : ℂ)) a Λ) (hTΛ : T ⊆ Λ) :
    Real.exp (-(∑ γ ∈ T, |zR γ| * Real.exp (a γ))) ≤ polymerZR incompat zR (Λ \ T) / polymerZR incompat zR Λ ∧
    polymerZR incompat zR (Λ \ T) / polymerZR incompat zR Λ ≤ Real.exp (∑ γ ∈ T, |zR γ| * Real.exp (a γ)) := by
  induction T using Finset.induction_on generalizing Λ with
  | empty =>
    have hpos := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP Λ Finset.Subset.rfl).1
    rw [Finset.sdiff_empty, div_self hpos.ne', Finset.sum_empty, neg_zero, Real.exp_zero]; exact ⟨le_rfl, le_rfl⟩
  | insert γ T hγT ih =>
    have hγΛ := hTΛ (Finset.mem_insert_self γ T)
    have hTΛ' : T ⊆ Λ.erase γ := fun x hx => Finset.mem_erase.mpr ⟨fun h => hγT (h ▸ hx), hTΛ (Finset.mem_insert_of_mem hx)⟩
    have hKP' := hKP.mono (Finset.erase_subset γ Λ)
    have hpos' := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP' (Λ.erase γ) Finset.Subset.rfl).1
    have hposT := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP' (Λ.erase γ \ T) Finset.sdiff_subset).1
    have hpos := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP Λ Finset.Subset.rfl).1
    have h1 := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP Λ Finset.Subset.rfl).2 γ hγΛ
    have h2 := ih hKP' hTΛ'
    have hProd : polymerZR incompat zR (Λ \ insert γ T) / polymerZR incompat zR Λ =
        (polymerZR incompat zR (Λ.erase γ \ T) / polymerZR incompat zR (Λ.erase γ)) *
          (polymerZR incompat zR (Λ.erase γ) / polymerZR incompat zR Λ) := by
      have hs : Λ \ insert γ T = Λ.erase γ \ T := by ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hs]; field_simp [hpos'.ne']
    rw [hProd, Finset.sum_insert hγT, neg_add, Real.exp_add, Real.exp_add,
      mul_comm (Real.exp (-(|zR γ| * Real.exp (a γ)))), mul_comm (Real.exp (|zR γ| * Real.exp (a γ)))]
    exact ⟨mul_le_mul h2.1 h1.1 (Real.exp_nonneg _) (div_nonneg hposT.le hpos'.le),
      mul_le_mul h2.2 h1.2 (div_nonneg hpos'.le hpos.le) (Real.exp_nonneg _)⟩

theorem abs_log_polymerZR_sdiff_ratio_le
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {zR : P → ℝ} {a : P → ℝ} {Λ T : Finset P}
    (hKP : KoteckyPreissCond incompat (fun γ => (zR γ : ℂ)) a Λ) (hTΛ : T ⊆ Λ) :
    |Real.log (polymerZR incompat zR (Λ \ T) / polymerZR incompat zR Λ)| ≤ ∑ γ ∈ T, |zR γ| * Real.exp (a γ) := by
  have hpos := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP Λ Finset.Subset.rfl).1
  have hposT := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP (Λ \ T) Finset.sdiff_subset).1
  have hb := polymerZR_sdiff_ratio_bounds hRefl hSymm hKP hTΛ
  rw [abs_le]; exact ⟨by have h := Real.log_le_log (Real.exp_pos _) hb.1; rwa [Real.log_exp] at h,
    by have h := Real.log_le_log (div_pos hposT hpos) hb.2; rwa [Real.log_exp] at h⟩

lemma abs_log_sub_log_le {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / m := by
  have hOne : ∀ {x y : ℝ}, 0 < x → m ≤ y → Real.log x - Real.log y ≤ |x - y| / m := fun {x y} hx hy => by
    have hy0 := lt_of_lt_of_le hm hy
    by_cases hxy : y ≤ x
    · calc Real.log x - Real.log y = Real.log (x / y) := (Real.log_div hx.ne' hy0.ne').symm
        _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy0)
        _ = (x - y) / y := by field_simp [hy0.ne']
        _ ≤ (x - y) / m := div_le_div_of_nonneg_left (by linarith) hm hy
        _ = |x - y| / m := by rw [abs_of_nonneg (by linarith)]
    · exact (show Real.log x - Real.log y ≤ 0 by linarith [Real.log_le_log hx (le_of_not_ge hxy)]).trans (div_nonneg (abs_nonneg _) hm.le)
  rw [abs_le]; exact ⟨by have := hOne (lt_of_lt_of_le hm hv) hu; rw [abs_sub_comm] at this; linarith, hOne (lt_of_lt_of_le hm hu) hv⟩

/-- Invariance of `polymerZR` under an embedding preserving incompatibility and activities. -/
lemma polymerZR_map_eq {Q : Type*} [DecidableEq Q] {incompatQ : Q → Q → Prop} [DecidableRel incompatQ]
    (f : P ↪ Q) (zP : P → ℝ) (zQ : Q → ℝ) (Λ : Finset P)
    (hInc : ∀ γ₁ γ₂, incompatQ (f γ₁) (f γ₂) ↔ incompat γ₁ γ₂) (hAct : ∀ γ, zQ (f γ) = zP γ) :
    polymerZR incompatQ zQ (Λ.map f) = polymerZR incompat zP Λ := by
  classical unfold polymerZR
  refine (Finset.sum_nbij' (fun Γ => Γ.map f) (fun Γ' => Λ.filter (fun γ => f γ ∈ Γ')) ?_ ?_ ?_ ?_ ?_).symm
  · intro Γ hΓ; rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hSub)), fun x hx y hy hxy => ?_⟩
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩; rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    rw [hInc]; exact hComp a ha b hb (fun h => hxy (congrArg f h))
  · intro Γ' hΓ'; rcases Finset.mem_filter.mp hΓ' with ⟨_, hComp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), fun a ha b hb hab => ?_⟩
    rw [← hInc]; exact hComp (f a) (Finset.mem_filter.mp ha).2 (f b) (Finset.mem_filter.mp hb).2 (fun h => hab (f.injective h))
  · intro Γ hΓ; have hSub := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
    ext γ; simp only [Finset.mem_filter, Finset.mem_map, f.injective.eq_iff, exists_eq_right]; exact ⟨fun h => h.2, fun h => ⟨hSub h, h⟩⟩
  · intro Γ' hΓ'; have hSub := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ').1
    ext x; simp only [Finset.mem_map, Finset.mem_filter]; constructor
    · rintro ⟨γ, ⟨_, hγ⟩, rfl⟩; exact hγ
    · intro hx; rcases Finset.mem_map.mp (hSub hx) with ⟨γ, hγΛ, rfl⟩; exact ⟨γ, ⟨hγΛ, hx⟩, rfl⟩
  · intro Γ _; rw [Finset.prod_map]; exact (Finset.prod_congr rfl fun γ _ => hAct γ).symm

end RealPolymerZ

/-! ### 2. Lexicographic Telescoping Identity on `ℤ⁴` -/

section LexTelescoping

/-- Lexicographic order wrapper for 4D integer sites `SiteZ4 = Fin 4 → ℤ`. -/
@[ext] structure SiteLex where
  val : SiteZ4
deriving DecidableEq

def siteLexLt (u v : SiteZ4) : Prop :=
  u 0 < v 0 ∨ (u 0 = v 0 ∧ (u 1 < v 1 ∨ (u 1 = v 1 ∧ (u 2 < v 2 ∨ (u 2 = v 2 ∧ u 3 < v 3)))))
instance instDecidableRelSiteLexLt : DecidableRel siteLexLt := fun _ _ => by unfold siteLexLt; infer_instance
lemma siteLexLt_irrefl (u : SiteZ4) : ¬ siteLexLt u u := by unfold siteLexLt; omega
lemma siteLexLt_trans {u v w : SiteZ4} (h1 : siteLexLt u v) (h2 : siteLexLt v w) : siteLexLt u w := by unfold siteLexLt at h1 h2 ⊢; omega

lemma siteLexLt_trichotomy (u v : SiteZ4) : siteLexLt u v ∨ u = v ∨ siteLexLt v u := by
  by_cases h0 : u 0 < v 0; · exact Or.inl (Or.inl h0)
  by_cases h0' : v 0 < u 0; · exact Or.inr (Or.inr (Or.inl h0'))
  have e0 : u 0 = v 0 := by omega
  by_cases h1 : u 1 < v 1; · exact Or.inl (Or.inr ⟨e0, Or.inl h1⟩)
  by_cases h1' : v 1 < u 1; · exact Or.inr (Or.inr (Or.inr ⟨e0.symm, Or.inl h1'⟩))
  have e1 : u 1 = v 1 := by omega
  by_cases h2 : u 2 < v 2; · exact Or.inl (Or.inr ⟨e0, Or.inr ⟨e1, Or.inl h2⟩⟩)
  by_cases h2' : v 2 < u 2; · exact Or.inr (Or.inr (Or.inr ⟨e0.symm, Or.inr ⟨e1.symm, Or.inl h2'⟩⟩))
  have e2 : u 2 = v 2 := by omega
  by_cases h3 : u 3 < v 3; · exact Or.inl (Or.inr ⟨e0, Or.inr ⟨e1, Or.inr ⟨e2, h3⟩⟩⟩)
  by_cases h3' : v 3 < u 3; · exact Or.inr (Or.inr (Or.inr ⟨e0.symm, Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h3'⟩⟩⟩))
  have e3 : u 3 = v 3 := by omega
  exact Or.inr (Or.inl (funext fun ρ => by fin_cases ρ <;> assumption))

instance instLinearOrderSiteLex : LinearOrder SiteLex where
  le a b := siteLexLt a.val b.val ∨ a = b
  lt a b := siteLexLt a.val b.val
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h1 h2 := by rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl; exact Or.inl (siteLexLt_trans h1 h2); exact Or.inl h1; exact Or.inl h2; exact Or.inr rfl
  lt_iff_le_not_ge _ _ := ⟨fun h => ⟨Or.inl h, fun hba => by rcases hba with hba | hEq; exact siteLexLt_irrefl _ (siteLexLt_trans h hba); subst hEq; exact siteLexLt_irrefl _ h⟩,
    fun ⟨hab, hnba⟩ => hab.resolve_right fun h => hnba (Or.inr h.symm)⟩
  le_antisymm _ _ hab hba := by
    rcases hab with hab | rfl; · rcases hba with hba | hEq; exact absurd (siteLexLt_trans hab hba) (siteLexLt_irrefl _); subst hEq; exact absurd hab (siteLexLt_irrefl _)
    · rfl
  le_total a b := by rcases siteLexLt_trichotomy a.val b.val with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr (SiteLex.ext h)); exact Or.inr (Or.inl h)
  toDecidableLE a b := by change Decidable (siteLexLt a.val b.val ∨ a = b); infer_instance
  toDecidableLT a b := by change Decidable (siteLexLt a.val b.val); infer_instance
  toDecidableEq := inferInstance

def toSiteLex (v : SiteZ4) : SiteLex := ⟨v⟩
lemma toSiteLex_injective : Function.Injective toSiteLex := fun _ _ h => congrArg SiteLex.val h
lemma toSiteLex_shiftSiteZ4_lt_iff (w u v : SiteZ4) : toSiteLex (shiftSiteZ4 w u) < toSiteLex (shiftSiteZ4 w v) ↔ toSiteLex u < toSiteLex v := by
  change siteLexLt (shiftSiteZ4 w u) (shiftSiteZ4 w v) ↔ siteLexLt u v; unfold siteLexLt shiftSiteZ4; omega
lemma toSiteLex_shiftSiteZ4_le_iff (w u v : SiteZ4) : toSiteLex (shiftSiteZ4 w u) ≤ toSiteLex (shiftSiteZ4 w v) ↔ toSiteLex u ≤ toSiteLex v := by
  simp only [le_iff_lt_or_eq, toSiteLex_shiftSiteZ4_lt_iff, toSiteLex_injective.eq_iff, funext_iff, shiftSiteZ4]
  exact or_congr_right (forall_congr' fun _ => by omega)

variable {P : Type*} [DecidableEq P]
def lexLe (anchor : P → SiteZ4) (Λ : Finset P) (v : SiteZ4) : Finset P := Λ.filter (fun γ => toSiteLex (anchor γ) ≤ toSiteLex v)
def lexEq (anchor : P → SiteZ4) (Λ : Finset P) (v : SiteZ4) : Finset P := Λ.filter (fun γ => anchor γ = v)
noncomputable def localFreeEnergy (incompat : P → P → Prop) [DecidableRel incompat]
    (zR : P → ℝ) (anchor : P → SiteZ4) (Λ : Finset P) (v : SiteZ4) : ℝ :=
  -Real.log (polymerZR incompat zR (lexLe anchor Λ v \ lexEq anchor Λ v) / polymerZR incompat zR (lexLe anchor Λ v))

/-- **Exact Lexicographic Telescoping Identity:** `log (polymerZR Λ) = ∑ v ∈ V, localFreeEnergy Λ v`. -/
theorem log_polymerZR_eq_sum_localFreeEnergy {incompat : P → P → Prop} [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {zR : P → ℝ} {a : P → ℝ} (anchor : P → SiteZ4) :
    ∀ (V : Finset SiteZ4) (Λ : Finset P), KoteckyPreissCond incompat (fun γ => (zR γ : ℂ)) a Λ →
      (∀ γ ∈ Λ, anchor γ ∈ V) → Real.log (polymerZR incompat zR Λ) = ∑ v ∈ V, localFreeEnergy incompat zR anchor Λ v := by
  intro V; suffices h : ∀ n : ℕ, ∀ (V : Finset SiteZ4), V.card = n → ∀ (Λ : Finset P),
      KoteckyPreissCond incompat (fun γ => (zR γ : ℂ)) a Λ → (∀ γ ∈ Λ, anchor γ ∈ V) →
      Real.log (polymerZR incompat zR Λ) = ∑ v ∈ V, localFreeEnergy incompat zR anchor Λ v from h V.card V rfl
  intro n; induction n with
  | zero =>
    intro V hCard Λ _ hAnc; have hV : V = ∅ := Finset.card_eq_zero.mp hCard; subst hV
    have hΛ : Λ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => Finset.notMem_empty _ (hAnc γ hγ)
    subst hΛ; rw [polymerZR_empty, Real.log_one, Finset.sum_empty]
  | succ n ih =>
    intro V hCard Λ hKP hAnc
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨vmax, hvmax, hMaxEq⟩ := Finset.exists_mem_eq_sup' hVne toSiteLex
    have hvmax_ge : ∀ v ∈ V, toSiteLex v ≤ toSiteLex vmax := fun v hv => hMaxEq ▸ Finset.le_sup' toSiteLex hv
    set V' := V.erase vmax; set Λ' := Λ \ lexEq anchor Λ vmax
    have hLeMax : lexLe anchor Λ vmax = Λ := Finset.filter_true_of_mem fun γ hγ => hvmax_ge (anchor γ) (hAnc γ hγ)
    have hAnc' : ∀ γ ∈ Λ', anchor γ ∈ V' := fun γ hγ => by
      rcases Finset.mem_sdiff.mp hγ with ⟨hγΛ, hNotEq⟩
      exact Finset.mem_erase.mpr ⟨fun hEq => hNotEq (Finset.mem_filter.mpr ⟨hγΛ, hEq⟩), hAnc γ hγΛ⟩
    have hLocalEq : ∀ v ∈ V', localFreeEnergy incompat zR anchor Λ' v = localFreeEnergy incompat zR anchor Λ v := fun v hv => by
      rcases Finset.mem_erase.mp hv with ⟨hne, hvV⟩
      have hvlt : toSiteLex v < toSiteLex vmax := lt_of_le_of_ne (hvmax_ge v hvV) (fun h => hne (toSiteLex_injective h))
      have hLe : lexLe anchor Λ' v = lexLe anchor Λ v := by
        ext γ; simp only [lexLe, Λ', lexEq, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hγΛ, _⟩, hle⟩ => ⟨hγΛ, hle⟩, fun ⟨hγΛ, hle⟩ => ⟨⟨hγΛ, fun h => not_lt_of_ge (h.2 ▸ hle) hvlt⟩, hle⟩⟩
      have hEq : lexEq anchor Λ' v = lexEq anchor Λ v := by
        ext γ; simp only [lexEq, Λ', Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hγΛ, _⟩, heq⟩ => ⟨hγΛ, heq⟩, fun ⟨hγΛ, heq⟩ => ⟨⟨hγΛ, fun h => hne (heq.symm.trans h.2)⟩, heq⟩⟩
      simp only [localFreeEnergy, hLe, hEq]
    have hPosΛ := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP Λ Finset.Subset.rfl).1
    have hPosΛ' := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP Λ' Finset.sdiff_subset).1
    have hIH := ih V' (by rw [Finset.card_erase_of_mem hvmax, hCard]; omega) Λ' (hKP.mono Finset.sdiff_subset) hAnc'
    rw [← Finset.add_sum_erase V _ hvmax, ← Finset.sum_congr rfl hLocalEq, ← hIH]
    unfold localFreeEnergy; rw [hLeMax, Real.log_div hPosΛ'.ne' hPosΛ.ne']; ring

end LexTelescoping

/-! ### 3. Exact Plaquette-to-Site Ratio & Dangling-Free Minimal 4D Cluster Size (`≥ 6`) -/

private lemma card_plaq4D_plane (L : Fin 4 → ℕ) {μ ν : Fin 4} (hlt : μ < ν) :
    Fintype.card { v : Site4D L // μ < ν ∧ (v μ).1 < L μ ∧ (v ν).1 < L ν } =
      ∏ ρ : Fin 4, if ρ = μ ∨ ρ = ν then L ρ else L ρ + 1 := by
  classical
  let e : { v : Site4D L // μ < ν ∧ (v μ).1 < L μ ∧ (v ν).1 < L ν } ≃
      (∀ ρ : Fin 4, Fin (if ρ = μ ∨ ρ = ν then L ρ else L ρ + 1)) :=
    { toFun := fun ⟨v, _, hμ, hν⟩ ρ =>
        if h : ρ = μ ∨ ρ = ν then ⟨(v ρ).1, by rw [if_pos h]; rcases h with rfl | rfl <;> assumption⟩
        else ⟨(v ρ).1, by rw [if_neg h]; exact (v ρ).2⟩
      invFun := fun f =>
        ⟨fun ρ => ⟨(f ρ).1, by have hf := (f ρ).2; split_ifs at hf <;> omega⟩,
         ⟨hlt, by have hf := (f μ).2; simp only [true_or, ↓reduceIte] at hf; exact hf,
          by have hf := (f ν).2; simp only [or_true, ↓reduceIte] at hf; exact hf⟩⟩
      left_inv := fun ⟨v, _, _, _⟩ => Subtype.ext (funext fun ρ => Fin.ext (by by_cases h : ρ = μ ∨ ρ = ν <;> simp [h]))
      right_inv := fun f => funext fun ρ => Fin.ext (by by_cases h : ρ = μ ∨ ρ = ν <;> simp [h]) }
  rw [Fintype.card_congr e, Fintype.card_pi]; simp

theorem card_plaq4D_eq_sum (L : Fin 4 → ℕ) :
    Fintype.card (Plaq4D L) = ∑ p : DirPair4, ∏ ρ : Fin 4, if ρ = p.1.1 ∨ ρ = p.1.2 then L ρ else L ρ + 1 := by
  classical rw [Fintype.card_sigma]
  have hStep : ∀ μ : Fin 4, Fintype.card (Σ ν : Fin 4, { v : Site4D L // μ < ν ∧ (v μ).1 < L μ ∧ (v ν).1 < L ν }) =
      ∑ ν : Fin 4, if μ < ν then ∏ ρ : Fin 4, if ρ = μ ∨ ρ = ν then L ρ else L ρ + 1 else 0 := fun μ => by
    rw [Fintype.card_sigma]; refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hlt : μ < ν; · rw [if_pos hlt, card_plaq4D_plane L hlt]
    · rw [if_neg hlt, Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h, _, _⟩ => hlt h⟩
  simp_rw [hStep]; rw [← Finset.sum_product']
  let P : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)
  rw [show (∑ x ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4)),
      if x.1 < x.2 then ∏ ρ : Fin 4, if ρ = x.1 ∨ ρ = x.2 then L ρ else L ρ + 1 else 0) =
      ∑ x ∈ P, ∏ ρ : Fin 4, if ρ = x.1 ∨ ρ = x.2 then L ρ else L ρ + 1 by
    rw [Finset.sum_filter]; exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl]
  exact (Finset.sum_bij (fun (p : DirPair4) _ => p.1) (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
    (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).symm

/-- For any sequence of 4D boxes `LSeq` with all 4 side lengths tending to `∞`,
`|Plaq4D (LSeq k)| / ∏ ρ, LSeq k ρ → 6`. -/
theorem tendsto_card_plaq4D_div_volume (LSeq : ℕ → (Fin 4 → ℕ))
    (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => (Fintype.card (Plaq4D (LSeq k)) : ℝ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds 6) := by
  have hPlane : ∀ p : DirPair4, Tendsto (fun k => (∏ ρ : Fin 4, ((if ρ = p.1.1 ∨ ρ = p.1.2 then LSeq k ρ else LSeq k ρ + 1 : ℕ) : ℝ)) /
      (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds 1) := fun p => by
    have hCoord : ∀ ρ : Fin 4, Tendsto (fun k => ((if ρ = p.1.1 ∨ ρ = p.1.2 then LSeq k ρ else LSeq k ρ + 1 : ℕ) : ℝ) / (LSeq k ρ : ℝ)) atTop (nhds 1) := fun ρ => by
      by_cases h : ρ = p.1.1 ∨ ρ = p.1.2
      · simp only [if_pos h]
        exact tendsto_const_nhds.congr' (by filter_upwards [(tendsto_atTop.mp (hGrow ρ)) 1] with k hk; exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm)
      · simp only [if_neg h]
        have h1 : Tendsto (fun k => (1 : ℝ) + (1 : ℝ) / (LSeq k ρ : ℝ)) atTop (nhds 1) := by
          simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow ρ)))
        refine h1.congr' ?_
        filter_upwards [(tendsto_atTop.mp (hGrow ρ)) 1] with k hk
        have hpos : (LSeq k ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hpos]
    simpa only [Finset.prod_const_one, Finset.prod_div_distrib] using tendsto_finsetProd _ fun ρ _ => hCoord ρ
  have hSum := tendsto_finsetSum (Finset.univ : Finset DirPair4) fun p _ => hPlane p
  have hCard6 : (∑ _p : DirPair4, (1 : ℝ)) = 6 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]; exact_mod_cast (by decide : Fintype.card DirPair4 = 6)
  rw [hCard6] at hSum
  exact hSum.congr fun k => by rw [card_plaq4D_eq_sum, Nat.cast_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun p _ => by rw [Nat.cast_prod]

private lemma two_plaqs_share_at_most_one_link_z4 {p q : PlaqZ4} (hne : p ≠ q) {e₁ e₂ : LinkZ4}
    (h1p : e₁ ∈ plaqEdgesZ4 p) (h1q : e₁ ∈ plaqEdgesZ4 q) (h2p : e₂ ∈ plaqEdgesZ4 p) (h2q : e₂ ∈ plaqEdgesZ4 q) : e₁ = e₂ := by
  have hDet : ∀ {r : PlaqZ4}, e₁ ≠ e₂ → e₁ ∈ plaqEdgesZ4 r → e₂ ∈ plaqEdgesZ4 r →
      (∀ ρ : Fin 4, r.2 ρ = min (e₁.2 ρ) (e₂.2 ρ)) ∧
      (∀ ρ : Fin 4, (ρ = r.1.1.1 ∨ ρ = r.1.1.2) ↔ (ρ = e₁.1 ∨ ρ = e₂.1 ∨ e₁.2 ρ ≠ e₂.2 ρ)) := by
    intro r hene hr1 hr2; rcases r with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hμν : μ ≠ ν := ne_of_lt hlt
    simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
    rcases hr1 with rfl | rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hene | skip
    all_goals exact ⟨fun ρ => by by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp [stepZ4, h1, h2, hμν, hμν.symm],
      fun ρ => by by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp [stepZ4, h1, h2, hμν, hμν.symm]⟩
  by_contra hene; have hp := hDet hene h1p h2p; have hq := hDet hene h1q h2q
  have hv : p.2 = q.2 := funext fun ρ => (hp.1 ρ).trans (hq.1 ρ).symm
  have hd : ∀ ρ, (ρ = p.1.1.1 ∨ ρ = p.1.1.2) ↔ (ρ = q.1.1.1 ∨ ρ = q.1.1.2) := fun ρ => (hp.2 ρ).trans (hq.2 ρ).symm
  have h12 : p.1.1.1 = q.1.1.1 ∧ p.1.1.2 = q.1.1.2 := by
    rcases (hd p.1.1.1).mp (Or.inl rfl) with h1 | h1 <;> rcases (hd p.1.1.2).mp (Or.inr rfl) with h2 | h2
    · exact absurd (h1.trans h2.symm) (ne_of_lt p.1.2)
    · exact ⟨h1, h2⟩
    · exact absurd (lt_trans (h2 ▸ p.1.2) (h1 ▸ q.1.2)) (lt_irrefl _)
    · exact absurd (h1.trans h2.symm) (ne_of_lt p.1.2)
  exact hne (Prod.ext (Subtype.ext (Prod.ext h12.1 h12.2)) hv)

private lemma opposite_edge_plaqs_not_sharesLink_z4 {p₀ q₁ q₃ : PlaqZ4} (hne1 : q₁ ≠ p₀) (hne3 : q₃ ≠ p₀)
    (h1 : (p₀.1.1.1, p₀.2) ∈ plaqEdgesZ4 q₁) (h3 : (p₀.1.1.1, stepZ4 p₀.2 p₀.1.1.2) ∈ plaqEdgesZ4 q₃) : ¬ sharesLinkZ4 q₁ q₃ := by
  have hEB : ∀ {q : PlaqZ4} {e : LinkZ4}, e ∈ plaqEdgesZ4 q → ∀ ρ : Fin 4,
      q.2 ρ ≤ e.2 ρ ∧ e.2 ρ ≤ q.2 ρ + if ρ = q.1.1.1 ∨ ρ = q.1.1.2 then 1 else 0 := fun {q} {e} he ρ => by
    rcases q with ⟨⟨⟨α, β⟩, hlt⟩, w⟩; have hne := ne_of_lt hlt; simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> by_cases h1 : ρ = α <;> by_cases h2 : ρ = β <;> simp [stepZ4, h1, h2, hne, hne.symm]
  rcases p₀ with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hμν : μ ≠ ν := ne_of_lt hlt
  have hLow : q₁.2 ν + (if ν = q₁.1.1.1 ∨ ν = q₁.1.1.2 then 1 else 0) ≤ v ν := by
    rcases q₁ with ⟨⟨⟨α, β⟩, hlt1⟩, w⟩; simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 | h1 | h1 <;> simp only [Prod.mk.injEq] at h1 <;> rcases h1 with ⟨hd, hs⟩
    · subst hd; by_cases hνβ : ν = β
      · subst hνβ; exact absurd (Prod.ext (Subtype.ext rfl) hs.symm : (⟨(μ, ν), hlt1⟩, w) = (⟨(μ, ν), hlt⟩, v)) hne1
      · have := congrFun hs ν; simp [hμν.symm, hνβ]; omega
    · subst hd; have hνα : ν ≠ α := fun h => by subst h; exact lt_irrefl _ (hlt.trans hlt1)
      have := congrFun hs ν; simp [stepZ4, hνα] at this; simp [hνα, hμν.symm]; omega
    · subst hd; by_cases hνβ : ν = β
      · subst hνβ; have := congrFun hs ν; simp [stepZ4] at this ⊢; omega
      · have := congrFun hs ν; simp [stepZ4, hνβ] at this; simp [hνβ, hμν.symm]; omega
    · subst hd; have hνα : ν ≠ α := fun h => by subst h; exact lt_irrefl _ (hlt.trans hlt1)
      have := congrFun hs ν; simp [hνα, hμν.symm]; omega
  have hHigh : v ν + 1 ≤ q₃.2 ν := by
    rcases q₃ with ⟨⟨⟨α, β⟩, hlt3⟩, w⟩; simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with h3 | h3 | h3 | h3 <;> simp only [Prod.mk.injEq] at h3 <;> rcases h3 with ⟨hd, hs⟩
    · subst hd; have := congrFun hs ν; simp [stepZ4] at this; dsimp; omega
    · subst hd; have hνα : ν ≠ α := fun h => by subst h; exact lt_irrefl _ (hlt.trans hlt3)
      have := congrFun hs ν; simp [stepZ4, hνα] at this; dsimp; omega
    · subst hd; by_cases hνβ : ν = β
      · subst hνβ; exfalso; exact hne3 (Prod.ext (Subtype.ext rfl) (funext fun ρ => by
          have := congrFun hs ρ; dsimp only
          rcases eq_or_ne ρ ν with rfl | hρ
          · simp [stepZ4] at this; omega
          · simp [stepZ4, hρ] at this; omega))
      · have := congrFun hs ν; simp [stepZ4, hνβ] at this; dsimp; omega
    · subst hd; have := congrFun hs ν; simp [stepZ4] at this; dsimp; omega
  rintro ⟨e, he1, he3⟩; have := (hEB he1 ν).2; have := (hEB he3 ν).1; omega

/-- **Exact 3-Cube Minimal Dangling-Free Cluster Size in 4D:** Every nonempty `S : Finset PlaqZ4`
in which every link of every plaquette is shared by at least one other plaquette in `S` has
`6 ≤ S.card` (sharp: achieved by the 6-face boundary of an elementary 3-cube). -/
theorem card_ge_six_of_no_dangling {S : Finset PlaqZ4} (hNe : S.Nonempty)
    (hNoDang : ∀ p ∈ S, ∀ e ∈ plaqEdgesZ4 p, ∃ q ∈ S, q ≠ p ∧ e ∈ plaqEdgesZ4 q) : 6 ≤ S.card := by
  classical
  rcases hNe with ⟨p₀, hp₀⟩
  rcases hNoDang p₀ hp₀ _ (Finset.mem_insert_self _ _) with ⟨q₁, hq₁, hne1, h1⟩
  rcases hNoDang p₀ hp₀ _ (by simp [plaqEdgesZ4] : (p₀.1.1.1, stepZ4 p₀.2 p₀.1.1.2) ∈ plaqEdgesZ4 p₀) with ⟨q₃, hq₃, hne3, h3⟩
  have hNoSh := opposite_edge_plaqs_not_sharesLink_z4 hne1 hne3 h1 h3
  have hq13 : q₁ ≠ q₃ := fun h => hNoSh (h ▸ sharesLinkZ4_refl q₁)
  let f : LinkZ4 → PlaqZ4 := fun e => if h : e ∈ plaqEdgesZ4 q₁ then Classical.choose (hNoDang q₁ hq₁ e h) else q₁
  have hfSpec : ∀ e (he : e ∈ plaqEdgesZ4 q₁), f e ∈ S ∧ f e ≠ q₁ ∧ e ∈ plaqEdgesZ4 (f e) :=
    fun e he => by simp only [f, dif_pos he]; exact Classical.choose_spec (hNoDang q₁ hq₁ e he)
  have hfInj : Set.InjOn f (plaqEdgesZ4 q₁) := fun e₁ he1 e₂ he2 hEq => by
    have s1 := hfSpec e₁ he1; have s2 := hfSpec e₂ he2; rw [← hEq] at s2
    exact two_plaqs_share_at_most_one_link_z4 s1.2.1.symm he1 s1.2.2 he2 s2.2.2
  have hDisj : Disjoint ({q₁, q₃} : Finset PlaqZ4) ((plaqEdgesZ4 q₁).image f) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases Finset.mem_image.mp hx2 with ⟨e, he, rfl⟩; have s := hfSpec e he
      rcases Finset.mem_insert.mp hx1 with hq | hq; · exact s.2.1 hq
      · rw [Finset.mem_singleton] at hq; exact hNoSh ⟨e, he, hq ▸ s.2.2⟩
  calc 6 = ({q₁, q₃} : Finset PlaqZ4).card + ((plaqEdgesZ4 q₁).image f).card := by rw [Finset.card_pair hq13, Finset.card_image_of_injOn hfInj, card_plaqEdgesZ4]
    _ = (({q₁, q₃} : Finset PlaqZ4) ∪ (plaqEdgesZ4 q₁).image f).card := (Finset.card_union_of_disjoint hDisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.union_subset (Finset.insert_subset hq₁ (Finset.singleton_subset_iff.mpr hq₃))
        (Finset.image_subset_iff.mpr fun e he => (hfSpec e he).1))

/-- An ambient 4D link-connected plaquette cluster in `ℤ⁴`. -/
structure PlaqClusterZ4 where
  plaqs : Finset PlaqZ4
  nonempty : plaqs.Nonempty
  connected : IsLinkConnectedZ4 plaqs

@[ext] lemma PlaqClusterZ4.ext {γ₁ γ₂ : PlaqClusterZ4} (h : γ₁.plaqs = γ₂.plaqs) : γ₁ = γ₂ := by cases γ₁; cases γ₂; congr
instance instDecidableEqPlaqClusterZ4 : DecidableEq PlaqClusterZ4 := fun γ₁ γ₂ =>
  decidable_of_iff (γ₁.plaqs = γ₂.plaqs) ⟨PlaqClusterZ4.ext, congrArg PlaqClusterZ4.plaqs⟩

noncomputable def clustersIn (U : Finset PlaqZ4) : Finset PlaqClusterZ4 := by
  classical
  exact U.powerset.filterMap (fun S => if h : S.Nonempty ∧ IsLinkConnectedZ4 S then some ⟨S, h.1, h.2⟩ else none)
    (fun S₁ S₂ γ h₁ h₂ => by
      by_cases c1 : S₁.Nonempty ∧ IsLinkConnectedZ4 S₁ <;> by_cases c2 : S₂.Nonempty ∧ IsLinkConnectedZ4 S₂ <;> simp [c1, c2] at h₁ h₂
      exact (congrArg PlaqClusterZ4.plaqs h₁).trans (congrArg PlaqClusterZ4.plaqs h₂).symm)

lemma mem_clustersIn_iff {U : Finset PlaqZ4} {γ : PlaqClusterZ4} : γ ∈ clustersIn U ↔ γ.plaqs ⊆ U := by
  classical simp only [clustersIn, Finset.mem_filterMap, Finset.mem_powerset]; constructor
  · rintro ⟨S, hSU, hEq⟩; by_cases h : S.Nonempty ∧ IsLinkConnectedZ4 S
    · simp only [dif_pos h, Option.some.injEq] at hEq; rw [← hEq]; exact hSU
    · simp [dif_neg h] at hEq
  · intro hSub; exact ⟨γ.plaqs, hSub, by rw [dif_pos ⟨γ.nonempty, γ.connected⟩]⟩

def shiftClusterZ4 (w : SiteZ4) (γ : PlaqClusterZ4) : PlaqClusterZ4 where
  plaqs := γ.plaqs.map (shiftPlaqZ4 w)
  nonempty := γ.nonempty.map
  connected p hp q hq := by
    rw [Finset.mem_map] at hp hq; rcases hp with ⟨p₀, hp₀, rfl⟩; rcases hq with ⟨q₀, hq₀, rfl⟩
    have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 γ.plaqs) p₀ b →
        Relation.ReflTransGen (adjInZ4 (γ.plaqs.map (shiftPlaqZ4 w))) (shiftPlaqZ4 w p₀) (shiftPlaqZ4 w b) := by
      intro b hP; induction hP with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        rcases hxy.2.2 with ⟨e, hex, hey⟩
        exact ih.tail ⟨Finset.mem_map.mpr ⟨x, hxy.1, rfl⟩, Finset.mem_map.mpr ⟨y, hxy.2.1, rfl⟩,
          shiftLinkZ4 w e, by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e, hex, rfl⟩,
          by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e, hey, rfl⟩⟩
    exact hLift (γ.connected p₀ hp₀ q₀ hq₀)

def plaqSetEdgesZ4 (S : Finset PlaqZ4) : Finset LinkZ4 := S.biUnion plaqEdgesZ4

end EverythingIsALie.LatticeGauge.LatticeFreeEnergy
