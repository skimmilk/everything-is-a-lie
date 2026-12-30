/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopoleLocalSweeps

/-!
# Exact 4-Case Zero-Leakage Local Spanning Surface on the Free-Boundary 4D Box `Λ_N`

Constructs the exact zero-leakage local spanning surface `localSpanningSurface hN γ ρ` for any
closed integer 3-cochain `ρ` (`d₃ ρ = 0`) supported on a connected monopole polymer `γ : Polymer3 N`
in the contractible free-boundary 4D box `Λ_N = [0, N - 1]^4` (`N ≥ 2`, `H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`):

1. `localPlaqBox hN γ`: bounding plaquette finset of cardinality `≤ 6 (|γ| + 2)⁴`
   (`card_localPlaqBox_le`) with coordinate proximity `≤ |γ| + 1` (`localPlaqBox_coord_diff_le`).
2. `bd_localSpanningSurface`: exact `d₂ (localSpanningSurface hN γ ρ) = ρ` on ALL of `Λ_N`.
3. `localSpanningSurface_support`: zero leakage outside `localPlaqBox hN γ`.
4. `abs_localSpanningSurface_le`: uniform `L^∞` bound
   `|(localSpanningSurface hN γ ρ p : ℝ)| ≤ 4 * ∑ c ∈ γ.1, |(ρ c : ℝ)|`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

noncomputable section

section LocalSpanning

/-- Bounding plaquette finset `localPlaqBox hN γ` for a connected monopole polymer `γ`. -/
def localPlaqBox {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N) : Finset (BoxCell (isoL N) 2) :=
  if ∃ μ : Fin 4, min4 hN γ μ = 0 ∧ max4 hN γ μ + 1 = N - 1 then Finset.univ
  else Finset.univ.filter fun p =>
    ∀ ν : Fin 4, min4 hN γ ν ≤ (p.1.2 ν).val ∧ (p.1.2 ν).val ≤ max4 hN γ ν + 1

/-- Exact 4-case zero-leakage local spanning surface `localSpanningSurface hN γ ρ` for any
closed integer 3-cochain `ρ` (`d₃ ρ = 0`) supported in `γ.1`. -/
def localSpanningSurface {N : ℕ} [NeZero N] (hN : 2 ≤ N) (γ : Polymer3 N)
    (ρ : BCochain ℤ (isoL N) 3) : BCochain ℤ (isoL N) 2 :=
  if ∃ μ : Fin 4, min4 hN γ μ = 0 ∧ max4 hN γ μ + 1 = N - 1 then
    poincareH ℤ (isoL N) 2 ρ
  else if hB : ∃ μ : Fin 4, min4 hN γ μ = 0 ∧ max4 hN γ μ + 1 < N - 1 then
    sweepDown hB.choose 0 (max4 hN γ hB.choose) false ρ
  else if hC : ∃ μ : Fin 4, 0 < min4 hN γ μ ∧ max4 hN γ μ + 1 = N - 1 then
    sweepUp hC.choose (min4 hN γ hC.choose) ρ
  else
    let n0 := sweepDown 0 (min4 hN γ 0) (max4 hN γ 0) true ρ
    let ρ1 := projDown 0 (min4 hN γ 0) (max4 hN γ 0) ρ
    let n1 := sweepDown 1 (min4 hN γ 1) (max4 hN γ 1) true ρ1
    let ρ2 := projDown 1 (min4 hN γ 1) (max4 hN γ 1) ρ1
    let n2 := sweepDown 2 (min4 hN γ 2) (max4 hN γ 2) true ρ2
    n0 + n1 + n2

/-- Exact coboundary identity `d₂ (localSpanningSurface hN γ ρ) = ρ` on all of `Λ_N`. -/
theorem bd_localSpanningSurface {N : ℕ} [NeZero N] (hN : 2 ≤ N) (γ : Polymer3 N)
    {ρ : BCochain ℤ (isoL N) 3} (hClosed : bd ℤ (isoL N) 3 ρ = 0)
    (hSupp : ∀ c : BoxCell (isoL N) 3, ρ c ≠ 0 → c ∈ γ.1) :
    bd ℤ (isoL N) 2 (localSpanningSurface hN γ ρ) = ρ := by
  unfold localSpanningSurface
  by_cases hA : ∃ μ : Fin 4, min4 hN γ μ = 0 ∧ max4 hN γ μ + 1 = N - 1
  · rw [if_pos hA]; exact bd_poincareH_of_closed ℤ (isoL N) hClosed
  · rw [if_neg hA]
    by_cases hB : ∃ μ : Fin 4, min4 hN γ μ = 0 ∧ max4 hN γ μ + 1 < N - 1
    · rw [dif_pos hB]
      have hμ := hB.choose_spec
      have hBd := bd_sweepDown hB.choose 0 (max4 hN γ hB.choose) false hClosed (by omega)
        (fun c hIn hne => ⟨trivial, (poly_coord_bounds hN γ (hSupp c hne) hB.choose).2.2.1 hIn⟩)
        (fun c hOut hne => ⟨trivial, (poly_coord_bounds hN γ (hSupp c hne) hB.choose).2.2.2.2 hOut hμ.2⟩)
      simpa using hBd
    · rw [dif_neg hB]
      by_cases hC : ∃ μ : Fin 4, 0 < min4 hN γ μ ∧ max4 hN γ μ + 1 = N - 1
      · rw [dif_pos hC]
        have hμ := hC.choose_spec
        exact bd_sweepUp hC.choose (min4 hN γ hC.choose) hClosed
          (fun c _ hne => (poly_coord_bounds hN γ (hSupp c hne) hC.choose).1)
          (fun c hOut hne => (poly_coord_bounds hN γ (hSupp c hne) hC.choose).2.2.2.1 hOut hμ.1)
      · rw [dif_neg hC]
        -- Case D: strictly interior (`0 < min4 γ μ ∧ max4 γ μ + 1 < N - 1` for every `μ : Fin 4`).
        have hInt : ∀ μ : Fin 4, 0 < min4 hN γ μ ∧ max4 hN γ μ + 1 < N - 1 := fun μ => by
          have hM := min4_le_max4 hN γ μ
          have h1 : 0 < min4 hN γ μ := by
            by_contra h0; push Not at h0
            have hz : min4 hN γ μ = 0 := by omega
            by_cases hEq : max4 hN γ μ + 1 = N - 1
            · exact hA ⟨μ, hz, hEq⟩
            · exact hB ⟨μ, hz, by omega⟩
          have h2 : max4 hN γ μ + 1 < N - 1 := by
            by_contra hGe; push Not at hGe
            exact hC ⟨μ, h1, by omega⟩
          exact ⟨h1, h2⟩
        let n0 := sweepDown 0 (min4 hN γ 0) (max4 hN γ 0) true ρ
        let ρ1 := projDown 0 (min4 hN γ 0) (max4 hN γ 0) ρ
        let n1 := sweepDown 1 (min4 hN γ 1) (max4 hN γ 1) true ρ1
        let ρ2 := projDown 1 (min4 hN γ 1) (max4 hN γ 1) ρ1
        let n2 := sweepDown 2 (min4 hN γ 2) (max4 hN γ 2) true ρ2
        let ρ3 := projDown 2 (min4 hN γ 2) (max4 hN γ 2) ρ2
        have hBd0 : bd ℤ (isoL N) 2 n0 = ρ - ρ1 := by
          simpa using bd_sweepDown 0 (min4 hN γ 0) (max4 hN γ 0) true hClosed (by have := (hInt 0).2; omega)
            (fun c hIn hne => ⟨(poly_coord_bounds hN γ (hSupp c hne) 0).1, (poly_coord_bounds hN γ (hSupp c hne) 0).2.2.1 hIn⟩)
            (fun c hOut hne => ⟨(poly_coord_bounds hN γ (hSupp c hne) 0).2.2.2.1 hOut (hInt 0).1,
              (poly_coord_bounds hN γ (hSupp c hne) 0).2.2.2.2 hOut (hInt 0).2⟩)
        have hCl1 : bd ℤ (isoL N) 3 ρ1 = 0 := by
          have hEq : ρ1 = ρ - bd ℤ (isoL N) 2 n0 := by rw [hBd0]; abel
          rw [hEq, map_sub, hClosed, bd_comp_bd, sub_self]
        have hS1 : ∀ c : BoxCell (isoL N) 3, ρ1 c ≠ 0 →
            (0 : Fin 4) ∈ c.1.1.1 ∧ (c.1.2 0).val = min4 hN γ 0 ∧
            ∀ ν : Fin 4, ν ≠ 0 →
              (ν ∈ c.1.1.1 → min4 hN γ ν ≤ (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ max4 hN γ ν) ∧
              (ν ∉ c.1.1.1 → min4 hN γ ν < (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ max4 hN γ ν) := fun c hne => by
          unfold ρ1 projDown at hne
          split_ifs at hne with h0
          · obtain ⟨t, _, hneT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            split_ifs at hneT with ht
            · have hc' := hSupp _ hneT
              refine ⟨h0.1, h0.2, fun ν hν => ?_⟩
              have hb := poly_coord_bounds hN γ hc' ν
              have hCoord : ((boxShift3At c 0 t ht).1.2 ν).val = (c.1.2 ν).val := by simp [boxShift3At, Function.update_of_ne hν]
              have hDir : (boxShift3At c 0 t ht).1.1.1 = c.1.1.1 := rfl
              rw [hCoord, hDir] at hb
              exact ⟨fun hIn => ⟨hb.1, hb.2.2.1 hIn⟩, fun hOut => ⟨hb.2.2.2.1 hOut (hInt ν).1, hb.2.2.2.2 hOut (hInt ν).2⟩⟩
            · exact absurd rfl hneT
          · exact absurd rfl hne
        have hBd1 : bd ℤ (isoL N) 2 n1 = ρ1 - ρ2 := by
          simpa using bd_sweepDown 1 (min4 hN γ 1) (max4 hN γ 1) true hCl1 (by have := (hInt 1).2; omega)
            (fun c hIn hne => ((hS1 c hne).2.2 1 (by decide)).1 hIn)
            (fun c hOut hne => ((hS1 c hne).2.2 1 (by decide)).2 hOut)
        have hCl2 : bd ℤ (isoL N) 3 ρ2 = 0 := by
          have hEq : ρ2 = ρ1 - bd ℤ (isoL N) 2 n1 := by rw [hBd1]; abel
          rw [hEq, map_sub, hCl1, bd_comp_bd, sub_self]
        have hS2 : ∀ c : BoxCell (isoL N) 3, ρ2 c ≠ 0 →
            (0 : Fin 4) ∈ c.1.1.1 ∧ (1 : Fin 4) ∈ c.1.1.1 ∧
            (c.1.2 0).val = min4 hN γ 0 ∧ (c.1.2 1).val = min4 hN γ 1 ∧
            ∀ ν : Fin 4, ν ≠ 0 → ν ≠ 1 →
              (ν ∈ c.1.1.1 → min4 hN γ ν ≤ (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ max4 hN γ ν) ∧
              (ν ∉ c.1.1.1 → min4 hN γ ν < (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ max4 hN γ ν) := fun c hne => by
          unfold ρ2 projDown at hne
          split_ifs at hne with h1
          · obtain ⟨t, _, hneT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            split_ifs at hneT with ht
            · have hPrev := hS1 _ hneT
              have hC0 : ((boxShift3At c 1 t ht).1.2 0).val = (c.1.2 0).val := by simp [boxShift3At]
              refine ⟨hPrev.1, h1.1, hC0 ▸ hPrev.2.1, h1.2, fun ν hν0 hν1 => ?_⟩
              have hb := hPrev.2.2 ν hν0
              have hCν : ((boxShift3At c 1 t ht).1.2 ν).val = (c.1.2 ν).val := by simp [boxShift3At, Function.update_of_ne hν1]
              have hD : (boxShift3At c 1 t ht).1.1.1 = c.1.1.1 := rfl
              rwa [hCν, hD] at hb
            · exact absurd rfl hneT
          · exact absurd rfl hne
        have hBd2 : bd ℤ (isoL N) 2 n2 = ρ2 - ρ3 := by
          simpa using bd_sweepDown 2 (min4 hN γ 2) (max4 hN γ 2) true hCl2 (by have := (hInt 2).2; omega)
            (fun c hIn hne => ((hS2 c hne).2.2.2.2 2 (by decide) (by decide)).1 hIn)
            (fun c hOut hne => ((hS2 c hne).2.2.2.2 2 (by decide) (by decide)).2 hOut)
        have hCl3 : bd ℤ (isoL N) 3 ρ3 = 0 := by
          have hEq : ρ3 = ρ2 - bd ℤ (isoL N) 2 n2 := by rw [hBd2]; abel
          rw [hEq, map_sub, hCl2, bd_comp_bd, sub_self]
        have hS3 : ∀ c : BoxCell (isoL N) 3, ρ3 c ≠ 0 →
            (0 : Fin 4) ∈ c.1.1.1 ∧ (1 : Fin 4) ∈ c.1.1.1 ∧ (2 : Fin 4) ∈ c.1.1.1 ∧
            (c.1.2 0).val = min4 hN γ 0 ∧ (c.1.2 1).val = min4 hN γ 1 ∧ (c.1.2 2).val = min4 hN γ 2 ∧
            min4 hN γ 3 < (c.1.2 3).val := fun c hne => by
          unfold ρ3 projDown at hne
          split_ifs at hne with h2
          · obtain ⟨t, _, hneT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            split_ifs at hneT with ht
            · have hPrev := hS2 _ hneT
              have hC0 : ((boxShift3At c 2 t ht).1.2 0).val = (c.1.2 0).val := by simp [boxShift3At]
              have hC1 : ((boxShift3At c 2 t ht).1.2 1).val = (c.1.2 1).val := by simp [boxShift3At]
              have hC3 : ((boxShift3At c 2 t ht).1.2 3).val = (c.1.2 3).val := by simp [boxShift3At]
              have h3Not : (3 : Fin 4) ∉ c.1.1.1 := by
                intro h3In
                have hAll : c.1.1.1 = Finset.univ := by
                  ext ν; simp only [Finset.mem_univ, iff_true]
                  fin_cases ν; exact hPrev.1; exact hPrev.2.1; exact h2.1; exact h3In
                have hCard := c.1.1.2; rw [hAll] at hCard; simp at hCard
              have h3b := (hPrev.2.2.2.2 3 (by decide) (by decide)).2 h3Not
              exact ⟨hPrev.1, hPrev.2.1, h2.1, hC0 ▸ hPrev.2.2.1, hC1 ▸ hPrev.2.2.2.1, h2.2, hC3 ▸ h3b.1⟩
            · exact absurd rfl hneT
          · exact absurd rfl hne
        have hρ3Zero : ρ3 = 0 := by
          ext c; by_contra hne
          have hc := hS3 c hne
          -- By induction on `t`, `ρ3` vanishes on `c` shifted to `x_3 = t` for every `t < N`.
          have hNot3 : (3 : Fin 4) ∉ c.1.1.1 := fun h3 => by
            have hAll : c.1.1.1 = Finset.univ := by
              ext a; simp only [Finset.mem_univ, iff_true]
              fin_cases a; exact hc.1; exact hc.2.1; exact hc.2.2.1; exact h3
            have hCard := c.1.1.2; rw [hAll] at hCard; simp at hCard
          let mk3 : ∀ (s : ℕ), s < N → BoxCell (isoL N) 3 := fun s hs =>
            ⟨(c.1.1, Function.update c.1.2 3 ⟨s, by dsimp only [isoL]; exact hs⟩), fun ν hν => by
              have hne3 : ν ≠ 3 := fun h => hNot3 (h ▸ hν)
              simpa [Function.update_of_ne hne3] using c.2 ν hν⟩
          have hZeroAt : ∀ (t : ℕ) (ht : t < N), ρ3 (mk3 t ht) = 0 := fun t => by
            induction t with
            | zero =>
              intro ht; by_contra hne0
              have := (hS3 _ hne0).2.2.2.2.2.2; simp [mk3] at this
            | succ t ih =>
              intro ht
              let q : BoxCell (isoL N) 4 :=
                ⟨(⟨Finset.univ, by simp⟩, Function.update c.1.2 3 ⟨t, by dsimp only [isoL]; omega⟩), fun ν _ => by
                  dsimp only [isoL]; fin_cases ν
                  · simpa using c.2 0 hc.1
                  · simpa using c.2 1 hc.2.1
                  · simpa using c.2 2 hc.2.2.1
                  · simpa using ht⟩
              have hBdQ := congrFun hCl3 q
              simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Int.cast_id] at hBdQ
              have hKillOther : ∀ ν : Fin 4, ν ≠ 3 →
                  (if hν : ν ∈ q.1.1.1 then orientSign ν q.1.1.1 * (ρ3 (boxFacePlus q ν hν) - ρ3 (boxFaceMinus q ν hν)) else 0) = 0 := fun ν hν3 => by
                rw [dif_pos (Finset.mem_univ ν)]
                have hP0 : ρ3 (boxFacePlus q ν (Finset.mem_univ ν)) = 0 := by
                  by_contra hneP; have h3 := hS3 _ hneP
                  have hNot : ν ∉ (boxFacePlus q ν (Finset.mem_univ ν)).1.1.1 := Finset.notMem_erase _ _
                  fin_cases ν; exact hNot h3.1; exact hNot h3.2.1; exact hNot h3.2.2.1; exact absurd rfl hν3
                have hM0 : ρ3 (boxFaceMinus q ν (Finset.mem_univ ν)) = 0 := by
                  by_contra hneM; have h3 := hS3 _ hneM
                  have hNot : ν ∉ (boxFaceMinus q ν (Finset.mem_univ ν)).1.1.1 := Finset.notMem_erase _ _
                  fin_cases ν; exact hNot h3.1; exact hNot h3.2.1; exact hNot h3.2.2.1; exact absurd rfl hν3
                rw [hP0, hM0, sub_self, mul_zero]
              rw [Finset.sum_eq_single (3 : Fin 4) (fun ν _ hν => hKillOther ν hν) (fun h => absurd (Finset.mem_univ 3) h),
                dif_pos (Finset.mem_univ 3)] at hBdQ
              have hDir3 : c.1.1.1 = Finset.univ.erase 3 := by
                ext a; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                fin_cases a
                · exact ⟨fun _ => by decide, fun _ => hc.1⟩
                · exact ⟨fun _ => by decide, fun _ => hc.2.1⟩
                · exact ⟨fun _ => by decide, fun _ => hc.2.2.1⟩
                · exact ⟨fun h3 => absurd h3 hNot3, fun h => absurd rfl h⟩
              have hFM : boxFaceMinus q 3 (Finset.mem_univ 3) = mk3 t (by omega) :=
                boxCell_ext (by simp [boxFaceMinus, q, mk3, hDir3]) fun _ => rfl
              have hFP : boxFacePlus q 3 (Finset.mem_univ 3) = mk3 (t + 1) ht :=
                boxCell_ext (by simp [boxFacePlus, q, mk3, hDir3]) fun ρ' => by by_cases h1 : ρ' = 3 <;> simp [boxFacePlus, q, mk3, boxStep, h1]
              rw [hFM, hFP, ih (by omega), sub_zero] at hBdQ
              exact (mul_eq_zero.mp hBdQ).resolve_left (by
                have hSq := orientSign_sq_eq_one 3 q.1.1.1; intro h0; rw [h0, mul_zero] at hSq; omega)
          have hCeq : c = mk3 (c.1.2 3).val (c.1.2 3).isLt :=
            boxCell_ext rfl fun ν => if hν : ν = 3 then by subst hν; simp [mk3] else by simp [mk3, Function.update_of_ne hν]
          exact hne (by rw [hCeq]; exact hZeroAt (c.1.2 3).val (c.1.2 3).isLt)
        rw [map_add, map_add, hBd0, hBd1, hBd2, hρ3Zero]; abel

/-- Zero leakage: `localSpanningSurface hN γ ρ` vanishes identically outside `localPlaqBox hN γ`. -/
theorem localSpanningSurface_support {N : ℕ} [NeZero N] (hN : 2 ≤ N) (γ : Polymer3 N)
    {ρ : BCochain ℤ (isoL N) 3} (hSupp : ∀ c : BoxCell (isoL N) 3, ρ c ≠ 0 → c ∈ γ.1)
    {p : BoxCell (isoL N) 2} (hp : p ∉ localPlaqBox hN γ) :
    localSpanningSurface hN γ ρ p = 0 := by
  unfold localPlaqBox at hp; unfold localSpanningSurface
  by_cases hA : ∃ μ : Fin 4, min4 hN γ μ = 0 ∧ max4 hN γ μ + 1 = N - 1
  · rw [if_pos hA] at hp; exact absurd (Finset.mem_univ p) hp
  · rw [if_neg hA] at hp ⊢
    have hNotBox : ¬ ∀ ν : Fin 4, min4 hN γ ν ≤ (p.1.2 ν).val ∧ (p.1.2 ν).val ≤ max4 hN γ ν + 1 := by
      simpa using hp
    have hSweepDownOut : ∀ (μ : Fin 4) (lo hi : ℕ) (truncLo : Bool) (σ : BCochain ℤ (isoL N) 3),
        (∀ c : BoxCell (isoL N) 3, σ c ≠ 0 → ∀ ν : Fin 4, min4 hN γ ν ≤ (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ max4 hN γ ν + 1) →
        (if truncLo then min4 hN γ μ ≤ lo else min4 hN γ μ = 0) → hi ≤ max4 hN γ μ →
        sweepDown μ lo hi truncLo σ p = 0 := fun μ lo hi truncLo σ hSσ hLo hHi => by
      unfold sweepDown
      by_cases hμ : μ ∉ p.1.1.1
      · rw [dif_pos hμ]
        by_cases hAct : if truncLo then lo < (p.1.2 μ).val else True
        · rw [if_pos hAct, mul_eq_zero]; right; refine Finset.sum_eq_zero fun t htMem => ?_
          split_ifs with ht
          · by_contra hne; have hc := hSσ _ hne
            apply hNotBox; intro ν
            by_cases hν : ν = μ
            · subst hν; have hI := Finset.mem_Icc.mp htMem
              cases truncLo <;> simp at hAct hLo <;> omega
            · have hEq : ((boxInsert3At p μ hμ t ht).1.2 ν).val = (p.1.2 ν).val := by simp [boxInsert3At, Function.update_of_ne hν]
              simpa [hEq] using hc ν
          · rfl
        · rw [if_neg hAct]
      · rw [dif_neg hμ]
    have hSuppBox : ∀ c : BoxCell (isoL N) 3, ρ c ≠ 0 →
        ∀ ν : Fin 4, min4 hN γ ν ≤ (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ max4 hN γ ν + 1 := fun c hne ν =>
      ⟨(poly_coord_bounds hN γ (hSupp c hne) ν).1, (poly_coord_bounds hN γ (hSupp c hne) ν).2.1⟩
    by_cases hB : ∃ μ : Fin 4, min4 hN γ μ = 0 ∧ max4 hN γ μ + 1 < N - 1
    · rw [dif_pos hB]; exact hSweepDownOut hB.choose 0 (max4 hN γ hB.choose) false ρ hSuppBox hB.choose_spec.1 le_rfl
    · rw [dif_neg hB]
      by_cases hC : ∃ μ : Fin 4, 0 < min4 hN γ μ ∧ max4 hN γ μ + 1 = N - 1
      · rw [dif_pos hC]; unfold sweepUp
        by_cases hμ : hC.choose ∉ p.1.1.1
        · rw [dif_pos hμ]
          by_cases hAct : min4 hN γ hC.choose < (p.1.2 hC.choose).val
          · rw [if_pos hAct, mul_eq_zero]; right; refine Finset.sum_eq_zero fun t _ => ?_
            split_ifs with ht
            · by_contra hne; have hc := hSuppBox _ hne
              apply hNotBox; intro ν
              by_cases hν : ν = hC.choose
              · subst hν; have hLt := (p.1.2 hC.choose).isLt; dsimp only [isoL] at hLt; have := hC.choose_spec.2; omega
              · have hEq : ((boxInsert3At p hC.choose hμ t ht).1.2 ν).val = (p.1.2 ν).val := by simp [boxInsert3At, Function.update_of_ne hν]
                simpa [hEq] using hc ν
            · rfl
          · rw [if_neg hAct]
        · rw [dif_neg hμ]
      · rw [dif_neg hC]
        have hProjBox : ∀ (μ : Fin 4) (σ : BCochain ℤ (isoL N) 3),
            (∀ c, σ c ≠ 0 → ∀ ν, min4 hN γ ν ≤ (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ max4 hN γ ν + 1) →
            ∀ c, projDown μ (min4 hN γ μ) (max4 hN γ μ) σ c ≠ 0 →
              ∀ ν, min4 hN γ ν ≤ (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ max4 hN γ ν + 1 := fun μ σ hSσ c hne ν => by
          unfold projDown at hne; split_ifs at hne with hμ
          · obtain ⟨t, _, hneT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            split_ifs at hneT with ht
            · by_cases hν : ν = μ
              · subst hν; have := (min4_le_max4 hN γ ν).1; omega
              · have hEq : ((boxShift3At c μ t ht).1.2 ν).val = (c.1.2 ν).val := by simp [boxShift3At, Function.update_of_ne hν]
                simpa [hEq] using hSσ _ hneT ν
            · exact absurd rfl hneT
          · exact absurd rfl hne
        have hS1 := hProjBox 0 ρ hSuppBox
        have hS2 := hProjBox 1 _ hS1
        simp only [Pi.add_apply,
          hSweepDownOut 0 (min4 hN γ 0) (max4 hN γ 0) true ρ hSuppBox le_rfl le_rfl,
          hSweepDownOut 1 (min4 hN γ 1) (max4 hN γ 1) true _ hS1 le_rfl le_rfl,
          hSweepDownOut 2 (min4 hN γ 2) (max4 hN γ 2) true _ hS2 le_rfl le_rfl, add_zero]

/-- Uniform `L^∞` bound `|(localSpanningSurface hN γ ρ p : ℝ)| ≤ 4 * ∑ c ∈ γ.1, |(ρ c : ℝ)|`. -/
theorem abs_localSpanningSurface_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (γ : Polymer3 N)
    {ρ : BCochain ℤ (isoL N) 3} (hSupp : ∀ c : BoxCell (isoL N) 3, ρ c ≠ 0 → c ∈ γ.1)
    (p : BoxCell (isoL N) 2) :
    |(localSpanningSurface hN γ ρ p : ℝ)| ≤ 4 * ∑ c ∈ γ.1, |(ρ c : ℝ)| := by
  have hSumEq : (∑ c : BoxCell (isoL N) 3, |(ρ c : ℝ)|) = ∑ c ∈ γ.1, |(ρ c : ℝ)| := by
    symm; refine Finset.sum_subset (Finset.subset_univ γ.1) fun c _ hc => ?_
    have h0 : ρ c = 0 := by by_contra hne; exact hc (hSupp c hne)
    simp [h0]
  have hNonneg : 0 ≤ ∑ c ∈ γ.1, |(ρ c : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold localSpanningSurface
  split_ifs
  · rw [poincareH_int_cast 2 ρ p]
    have h := abs_poincareH_le (L := isoL N) 2 (fun c => (ρ c : ℝ)) p; rw [hSumEq] at h; exact h
  · exact (abs_sweepDown_le _ _ _ _ ρ p).trans (by rw [hSumEq]; linarith)
  · exact (abs_sweepUp_le _ _ ρ p).trans (by rw [hSumEq]; linarith)
  · simp only [Pi.add_apply, Int.cast_add]
    have hLo0 : min4 hN γ 0 + 1 < N := by have := min4_le_max4 hN γ 0; omega
    have hLo1 : min4 hN γ 1 + 1 < N := by have := min4_le_max4 hN γ 1; omega
    have h0 := abs_sweepDown_le 0 (min4 hN γ 0) (max4 hN γ 0) true ρ p
    have h1 := (abs_sweepDown_le 1 (min4 hN γ 1) (max4 hN γ 1) true
        (projDown 0 (min4 hN γ 0) (max4 hN γ 0) ρ) p).trans
      (sum_abs_projDown_le 0 (min4 hN γ 0) (max4 hN γ 0) hLo0 ρ)
    have h2 := (abs_sweepDown_le 2 (min4 hN γ 2) (max4 hN γ 2) true
        (projDown 1 (min4 hN γ 1) (max4 hN γ 1) (projDown 0 (min4 hN γ 0) (max4 hN γ 0) ρ)) p).trans
      ((sum_abs_projDown_le 1 (min4 hN γ 1) (max4 hN γ 1) hLo1 _).trans
        (sum_abs_projDown_le 0 (min4 hN γ 0) (max4 hN γ 0) hLo0 ρ))
    rw [hSumEq] at h0 h1 h2
    have hTri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
    exact (hTri _ _ _).trans (by linarith)

/-- Uniform volume bound `(localPlaqBox hN γ).card ≤ 6 * (γ.1.card + 2) ^ 4`. -/
theorem card_localPlaqBox_le {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N) :
    (localPlaqBox hN γ).card ≤ 6 * (γ.1.card + 2) ^ 4 := by
  have hDirCard : Fintype.card (Dir 2) = 6 := by decide
  let emb : BoxCell (isoL N) 2 → Dir 2 × (Fin 4 → ℕ) := fun p => (p.1.1, fun ν => (p.1.2 ν).val)
  have hEmbInj : Function.Injective emb := fun p₁ p₂ hEq =>
    boxCell_ext (congrArg (fun x => x.1.1) hEq) fun ν => congrFun (congrArg Prod.snd hEq) ν
  unfold localPlaqBox
  split_ifs with hA
  · obtain ⟨μ, hMin, hMax⟩ := hA
    have hNle : N ≤ γ.1.card + 2 := by have := (min4_le_max4 hN γ μ).2.2; omega
    let target : Finset (Dir 2 × (Fin 4 → ℕ)) :=
      Finset.univ ×ˢ Fintype.piFinset fun _ : Fin 4 => Finset.range N
    have hSub : Finset.univ.image emb ⊆ target := fun x hx => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun ν => Finset.mem_range.mpr (p.1.2 ν).isLt⟩
    calc (Finset.univ : Finset (BoxCell (isoL N) 2)).card
        = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hEmbInj).symm
      _ ≤ target.card := Finset.card_le_card hSub
      _ = 6 * N ^ 4 := by simp [target, Finset.card_product, Fintype.card_piFinset, hDirCard]
      _ ≤ 6 * (γ.1.card + 2) ^ 4 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hNle 4)
  · let target : Finset (Dir 2 × (Fin 4 → ℕ)) :=
      Finset.univ ×ˢ Fintype.piFinset fun ν : Fin 4 => Finset.Icc (min4 hN γ ν) (max4 hN γ ν + 1)
    have hSub : ((Finset.univ : Finset (BoxCell (isoL N) 2)).filter fun p =>
        ∀ ν : Fin 4, min4 hN γ ν ≤ (p.1.2 ν).val ∧ (p.1.2 ν).val ≤ max4 hN γ ν + 1).image emb ⊆ target := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hP := (Finset.mem_filter.mp hp).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun ν => Finset.mem_Icc.mpr (hP ν)⟩
    calc ((Finset.univ : Finset (BoxCell (isoL N) 2)).filter _).card
        = (((Finset.univ : Finset (BoxCell (isoL N) 2)).filter _).image emb).card :=
          (Finset.card_image_of_injective _ hEmbInj).symm
      _ ≤ target.card := Finset.card_le_card hSub
      _ = 6 * ∏ ν : Fin 4, (max4 hN γ ν + 2 - min4 hN γ ν) := by
          simp [target, Finset.card_product, Fintype.card_piFinset, hDirCard, Nat.card_Icc]
      _ ≤ 6 * ∏ _ν : Fin 4, (γ.1.card + 2) := Nat.mul_le_mul_left 6 (Finset.prod_le_prod' fun ν _ => by
          have := min4_le_max4 hN γ ν; omega)
      _ = 6 * (γ.1.card + 2) ^ 4 := by simp

/-- Uniform coordinate proximity: every plaquette `p ∈ localPlaqBox hN γ` and every 3-cell
`c ∈ γ.1` differ by at most `|γ| + 1` in every coordinate `ν : Fin 4`. -/
theorem localPlaqBox_coord_diff_le {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N)
    {p : BoxCell (isoL N) 2} (hp : p ∈ localPlaqBox hN γ)
    {c : BoxCell (isoL N) 3} (hc : c ∈ γ.1) (ν : Fin 4) :
    (c.1.2 ν).val ≤ (p.1.2 ν).val + (γ.1.card + 1) ∧
    (p.1.2 ν).val ≤ (c.1.2 ν).val + (γ.1.card + 1) := by
  unfold localPlaqBox at hp
  split_ifs at hp with hA
  · obtain ⟨μ, hMin, hMax⟩ := hA
    have hNle : N ≤ γ.1.card + 2 := by have := (min4_le_max4 hN γ μ).2.2; omega
    have hP := (p.1.2 ν).isLt; have hC := (c.1.2 ν).isLt; dsimp only [isoL] at hP hC
    omega
  · have hP := (Finset.mem_filter.mp hp).2 ν
    have hC := poly_coord_bounds hN γ hc ν
    have hM := min4_le_max4 hN γ ν
    omega

end LocalSpanning

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
