/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DVillainModel

/-!
# Exact Cellular Hodge Star, Relative Cold-BC Poincaré Lemma & All-`N`, All-`β` Finite-Box Duality

Establishes the exact finite-box duality between the **free-BC** 4D `ℤ_N` Villain gauge theory on
`Λ_L = ∏_μ {0, …, L_μ - 1}` and the **cold-BC** 4D `ℤ_N` Villain gauge theory on the enlarged dual
box `Λ_{L+1}` (all boundary dual links fixed to `0 ∈ ZMod N`), for EVERY `N ≥ 1` (`[NeZero N]`),
EVERY `L` (`[∀ μ, NeZero (L μ)]`), and EVERY `β > 0`:

1. **Exact Transpose Poincaré Homotopy (`poincareHAdj`):**
   Dualizing `Box4DPoincare.poincareH` with respect to `bDot R` yields exactness of `bdAdj R L`
   over any commutative ring `R` (in particular `ZMod N`):
   - `ker(bdAdj R L 1) = im(bdAdj R L 2)` (`exists_bdAdj2_of_bdAdj1_eq_zero`),
   - `ker(bdAdj R L 2) = im(bdAdj R L 3)` with `bdAdj R L 3` injective (`bdAdj3_injective`),
   - Exact fiber cardinality `|ker(bdAdj (ZMod N) L 2)| = N ^ |BoxCell L 4|`.
2. **Exact Cellular Hodge Star (`boxHodgeCell`):**
   Bijection `BoxCell L k ≃ ColdIntCell L (4 - k)` (`k ≤ 4`) intertwining `bdAdj R L 2` on `Λ_L`
   with `bd R (boxDualL L) 1` on cold-interior 1-cochains of `Λ_{L+1}` up to the Levi-Civita sign
   `hodgeSign`.
3. **Cold-BC Partition Function & 't Hooft Magnetic Disorder Loop (`znColdDualZ`, `znColdThooftExpect`):**
   - Exact gauge invariance (`znColdThooftExpect_gauge_inv`) and homology-class surface
     independence (`znColdThooftExpect_surface_indep`, `znColdThooftExpect_int_mod_N`).
   - **Exact All-`N`, All-`β` Partition-Function Self-Duality (`znFreeZ_exact_duality`):**
     `znFreeZ L N β * N^{c_4} = √(1 / (2π β))^{c_2} * N^{c_3} * znColdDualZ L N (znDualBeta N β)`.
   - **Exact All-`N`, All-`β` Free-BC Wilson ↔ Cold-BC 't Hooft Duality
     (`znColdThooftExpect_eq_znFreeWilsonExpectRe`):**
     `znColdThooftExpect L N β (dualDefectOfSurface L N S) = znFreeWilsonExpectRe L N (znDualBeta N β) (bdAdj (ZMod N) L 1 S)`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Exact Transpose Poincaré Homotopy & Fiber Counting over `ZMod N` -/

section TransposePoincare

/-- Discrete adjoint `H_k* : BCochain R L k →ₗ[R] BCochain R L (k + 1)` of `poincareH R L k`. -/
def poincareHAdj (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (k : ℕ) :
    BCochain R L k →ₗ[R] BCochain R L (k + 1) where
  toFun β c := bDot R (poincareH R L k (Pi.single c (1 : R))) β
  map_add' β₁ β₂ := by ext c; exact bDot_add_right R _ β₁ β₂
  map_smul' r β := by ext c; exact bDot_smul_right R r _ β

lemma bDot_single_left (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ}
    (c : BoxCell L k) (β : BCochain R L k) : bDot R (Pi.single c (1 : R)) β = β c := by
  unfold bDot; simp [Pi.single_apply]

lemma bDot_poincareH_eq_adj (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (k : ℕ) (ω : BCochain R L (k + 1)) (β : BCochain R L k) :
    bDot R (poincareH R L k ω) β = bDot R ω (poincareHAdj R L k β) := by
  have hExp : ω = ∑ c : BoxCell L (k + 1), ω c • Pi.single c (1 : R) := by ext d; simp [Pi.single_apply]
  conv_lhs => rw [hExp, map_sum]
  unfold bDot at *; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  simp only [poincareHAdj, LinearMap.coe_mk, AddHom.coe_mk, bDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- **Exact Dual Poincaré Homotopy:** `H_k* (d_k* m) + d_{k+1}* (H_{k+1}* m) = m`. -/
theorem poincareHAdj_homotopy (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (k : ℕ) (m : BCochain R L (k + 1)) :
    poincareHAdj R L k (bdAdj R L k m) + bdAdj R L (k + 1) (poincareHAdj R L (k + 1) m) = m := by
  ext c; have h := congrArg (fun ω => bDot R ω m) (poincareH_homotopy R L k (Pi.single c (1 : R)))
  rw [bDot_add_left, bDot_bd_eq_bdAdj, bDot_poincareH_eq_adj, bDot_poincareH_eq_adj,
    bDot_bd_eq_bdAdj, bDot_single_left, bDot_single_left, bDot_single_left] at h; exact h

/-- Exactness of `bdAdj` at degrees 2 and 3. -/
theorem exists_bdAdj2_iff (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (m : BCochain R L 2) : bdAdj R L 1 m = 0 ↔ ∃ ρ : BCochain R L 3, bdAdj R L 2 ρ = m :=
  ⟨fun hm => ⟨poincareHAdj R L 2 m, by have h := poincareHAdj_homotopy R L 1 m; rwa [hm, map_zero, zero_add] at h⟩,
   fun ⟨ρ, hρ⟩ => hρ ▸ bdAdj_comp_bdAdj R ρ⟩

theorem exists_bdAdj3_iff (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (ρ : BCochain R L 3) : bdAdj R L 2 ρ = 0 ↔ ∃ τ : BCochain R L 4, bdAdj R L 3 τ = ρ :=
  ⟨fun hρ => ⟨poincareHAdj R L 3 ρ, by have h := poincareHAdj_homotopy R L 2 ρ; rwa [hρ, map_zero, zero_add] at h⟩,
   fun ⟨τ, hτ⟩ => hτ ▸ bdAdj_comp_bdAdj R τ⟩

/-- Injectivity of `d₃* : BCochain R L 4 →ₗ[R] BCochain R L 3` (since `C⁵(Λ_L) = ∅`). -/
theorem bdAdj3_injective (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] :
    Function.Injective (bdAdj R L 3) := by
  intro τ₁ τ₂ hEq
  have hDiff : bdAdj R L 3 (τ₁ - τ₂) = 0 := by rw [map_sub, hEq, sub_self]
  have h0 : τ₁ - τ₂ = 0 := by
    have h := poincareHAdj_homotopy R L 3 (τ₁ - τ₂)
    have h5 : poincareHAdj R L 4 (τ₁ - τ₂) = 0 := funext fun c => by
      have hc : c.1.1.1.card = 5 := c.1.1.2
      have hle : c.1.1.1.card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
      omega
    rw [hDiff, map_zero, zero_add, h5, map_zero] at h
    exact h.symm
  exact sub_eq_zero.mp h0

/-- Exact kernel cardinality `|ker(d₂*)| = N ^ |BoxCell L 4|` over `ZMod N`. -/
theorem card_ker_bdAdj2 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (N : ℕ) [NeZero N] :
    ((Finset.univ : Finset (BCochain (ZMod N) L 3)).filter (fun ρ => bdAdj (ZMod N) L 2 ρ = 0)).card =
      N ^ Fintype.card (BoxCell L 4) := by
  have hBij : ((Finset.univ : Finset (BCochain (ZMod N) L 3)).filter (fun ρ => bdAdj (ZMod N) L 2 ρ = 0)).card =
      Fintype.card (BCochain (ZMod N) L 4) := by
    symm
    refine Finset.card_bij (fun τ _ => bdAdj (ZMod N) L 3 τ) ?_ ?_ ?_
    · intro τ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, bdAdj_comp_bdAdj (ZMod N) τ⟩
    · intro τ₁ _ τ₂ _ h; exact bdAdj3_injective (ZMod N) L h
    · intro ρ hρ
      obtain ⟨τ, hτ⟩ := (exists_bdAdj3_iff (ZMod N) L ρ).mp (Finset.mem_filter.mp hρ).2
      exact ⟨τ, Finset.mem_univ _, hτ⟩
  rw [hBij, Fintype.card_fun, ZMod.card]

/-- Exact fiber summation over `d₂* : C³(Λ_L; ℤ_N) → ker(d₁*)`:
every coclosed 2-cochain `r` has exactly `N^{c_4}` preimages under `d₂*`. -/
theorem sum_over_bdAdj2_eq (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (N : ℕ) [NeZero N]
    (F : BCochain (ZMod N) L 2 → ℝ) :
    (∑ ρ : BCochain (ZMod N) L 3, F (bdAdj (ZMod N) L 2 ρ)) =
      (N : ℝ) ^ Fintype.card (BoxCell L 4) *
        ∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0),
          F r := by
  set Ω := (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0)
  have hMap : ∀ ρ ∈ (Finset.univ : Finset (BCochain (ZMod N) L 3)), bdAdj (ZMod N) L 2 ρ ∈ Ω :=
    fun ρ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, bdAdj_comp_bdAdj (ZMod N) ρ⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := bdAdj (ZMod N) L 2) hMap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr0 : bdAdj (ZMod N) L 1 r = 0 := (Finset.mem_filter.mp hr).2
  obtain ⟨ρ₀, hρ₀⟩ := (exists_bdAdj2_iff (ZMod N) L r).mp hr0
  have hFiberCard : ((Finset.univ : Finset (BCochain (ZMod N) L 3)).filter (fun ρ => bdAdj (ZMod N) L 2 ρ = r)).card =
      N ^ Fintype.card (BoxCell L 4) := by
    rw [← card_ker_bdAdj2 L N]
    refine Finset.card_bij (fun ρ _ => ρ - ρ₀) ?_ ?_ ?_
    · intro ρ hρ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, (Finset.mem_filter.mp hρ).2, hρ₀, sub_self]
    · intro ρ₁ _ ρ₂ _ h; exact sub_left_inj.mp h
    · intro η hη
      refine ⟨η + ρ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right η ρ₀⟩
      rw [map_add, (Finset.mem_filter.mp hη).2, hρ₀, zero_add]
  rw [Finset.sum_congr rfl fun ρ hρ => by rw [(Finset.mem_filter.mp hρ).2],
    Finset.sum_const, nsmul_eq_mul, hFiberCard, Nat.cast_pow]

end TransposePoincare

/-! ### 2. Exact Cellular Hodge Star `Λ_L ↔ ColdIntCell (L + 1)` -/

section CellularHodge

/-- Enlarged dual box side lengths `(L + 1)_μ = L_μ + 1`. -/
def boxDualL (L : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ => L μ + 1

instance instNeZeroBoxDualL (L : Fin 4 → ℕ) (μ : Fin 4) : NeZero (boxDualL L μ) :=
  ⟨Nat.succ_ne_zero _⟩

/-- A `k`-cell of `Λ_{L+1}` is **cold-interior** iff every transverse coordinate `α ∉ c.dir`
satisfies `1 ≤ y_α < L_α` (strictly off the boundary faces `y_α = 0` and `y_α = L_α`). -/
def IsColdIntCell (L : Fin 4 → ℕ) {k : ℕ} (c : BoxCell (boxDualL L) k) : Prop :=
  ∀ α : Fin 4, α ∉ c.1.1.1 → 1 ≤ (c.1.2 α).val ∧ (c.1.2 α).val < L α

instance instDecidableIsColdIntCell (L : Fin 4 → ℕ) {k : ℕ} (c : BoxCell (boxDualL L) k) :
    Decidable (IsColdIntCell L c) :=
  Fintype.decidableForallFintype

/-- Subtype of cold-interior `k`-cells of the dual box `Λ_{L+1}`. -/
abbrev ColdIntCell (L : Fin 4 → ℕ) (k : ℕ) := { c : BoxCell (boxDualL L) k // IsColdIntCell L c }

/-- Extend a cold-interior `k`-cochain on `Λ_{L+1}` by `0` on all boundary `k`-cells (cold BC). -/
def extendColdZero (R : Type*) [Zero R] (L : Fin 4 → ℕ) {k : ℕ}
    (ω : ColdIntCell L k → R) : BCochain R (boxDualL L) k :=
  fun c => if h : IsColdIntCell L c then ω ⟨c, h⟩ else 0

/-- Exact cellular Hodge star bijection `★ : BoxCell L k ≃ ColdIntCell L (4 - k)` (`k ≤ 4`). -/
def boxHodgeCell (L : Fin 4 → ℕ) {k : ℕ} (hk : k ≤ 4) :
    BoxCell L k ≃ ColdIntCell L (4 - k) where
  toFun c :=
    ⟨⟨(⟨c.1.1.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, c.1.1.2]⟩,
      fun α => if h : α ∈ c.1.1.1 then
        ⟨(c.1.2 α).val + 1, Nat.lt_succ_of_lt (c.2 α h)⟩
      else
        ⟨(c.1.2 α).val, Nat.lt_succ_of_lt (c.1.2 α).isLt⟩),
      fun α hα => by
        have hnot : α ∉ c.1.1.1 := Finset.mem_compl.mp hα
        simp only [dif_neg hnot, boxDualL]; exact Nat.succ_lt_succ (c.1.2 α).isLt⟩,
      fun α hα => by
        have hin : α ∈ c.1.1.1 := by simpa [Finset.mem_compl] using hα
        simp only [dif_pos hin]; exact ⟨Nat.succ_pos _, c.2 α hin⟩⟩
  invFun q :=
    ⟨(⟨q.1.1.1.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, q.1.1.1.2]; omega⟩,
      fun α => if h : α ∉ q.1.1.1.1 then
        ⟨(q.1.1.2 α).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (q.2 α h).2⟩
      else
        ⟨(q.1.1.2 α).val, Nat.lt_of_succ_lt_succ (q.1.2 α (not_not.mp h))⟩),
      fun α hα => by
        have hnot : α ∉ q.1.1.1.1 := Finset.mem_compl.mp hα
        have hq := q.2 α hnot
        simp only [dif_pos hnot]; omega⟩
  left_inv c := by
    refine boxCell_ext (compl_compl c.1.1.1) fun α => ?_
    by_cases h : α ∈ c.1.1.1
    · have hnot : α ∉ c.1.1.1ᶜ := by simpa using h
      simp [h, hnot]
    · have hin : α ∈ c.1.1.1ᶜ := by simpa using h
      simp [h, hin]
  right_inv q := by
    apply Subtype.ext
    refine boxCell_ext (compl_compl q.1.1.1.1) fun α => ?_
    by_cases h : α ∉ q.1.1.1.1
    · have hin : α ∈ q.1.1.1.1ᶜ := Finset.mem_compl.mpr h
      have hq := (q.2 α h).1
      simp [h, hin]; omega
    · have hnot : α ∉ q.1.1.1.1ᶜ := by simpa using h
      simp [h, hnot]

lemma card_coldIntCell (L : Fin 4 → ℕ) {k : ℕ} (hk : k ≤ 4) :
    Fintype.card (ColdIntCell L (4 - k)) = Fintype.card (BoxCell L k) :=
  (Fintype.card_congr (boxHodgeCell L hk)).symm

/-- Levi-Civita shuffle sign of `(I, Iᶜ)` in `Fin 4`. -/
def hodgeSign (I : Finset (Fin 4)) : ℤ :=
  ∏ a ∈ I, ∏ b ∈ Iᶜ, if b < a then (-1 : ℤ) else 1

lemma hodgeSign_sq (I : Finset (Fin 4)) : hodgeSign I * hodgeSign I = 1 := by
  revert I; decide

lemma orientSign_hodge_intertwine (I : Finset (Fin 4)) (ν : Fin 4) (hν : ν ∉ I) :
    orientSign ν Iᶜ * hodgeSign (insert ν I) =
      (-1 : ℤ) ^ I.card * hodgeSign I * orientSign ν (insert ν I) := by
  revert I ν; decide

/-- Signed cellular Hodge star `★₁ : BCochain R L 3 → (ColdIntCell L 1 → R)`. -/
def hodgeStar1 (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (ρ : BCochain R L 3) :
    ColdIntCell L 1 → R :=
  fun q =>
    let c := (boxHodgeCell L (k := 3) (by omega)).symm q
    (hodgeSign c.1.1.1 : R) * ρ c

lemma hodgeStar1_apply (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (ρ : BCochain R L 3)
    (c : BoxCell L 3) :
    hodgeStar1 R L ρ (boxHodgeCell L (k := 3) (by omega) c) = (hodgeSign c.1.1.1 : R) * ρ c := by
  simp [hodgeStar1]

/-- **Exact Cellular Hodge Intertwining (`d₁ ∘ ★₁ = -★₂ ∘ d₂*`):**
for every 3-cochain `ρ` on `Λ_L` and every plaquette `p : BoxCell L 2`,
`d₁ (extendColdZero (★₁ ρ)) (★p) = -(hodgeSign p.dir) * (d₂* ρ) p`. -/
theorem bd_extendColdZero_hodgeStar1 (R : Type*) [CommRing R] (L : Fin 4 → ℕ)
    (ρ : BCochain R L 3) (p : BoxCell L 2) :
    bd R (boxDualL L) 1 (extendColdZero R L (hodgeStar1 R L ρ))
        (boxHodgeCell L (k := 2) (by omega) p).1 =
      -(hodgeSign p.1.1.1 : R) * bdAdj R L 2 ρ p := by
  simp only [bd, bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hν : ν ∉ p.1.1.1
  · have hνc : ν ∈ (boxHodgeCell L (k := 2) (by omega) p).1.1.1.1 := Finset.mem_compl.mpr hν
    rw [dif_pos hνc, dif_pos hν]
    have hDirErase : p.1.1.1ᶜ.erase ν = (insert ν p.1.1.1)ᶜ := by
      ext α; simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, not_or]
    have hPlus : extendColdZero R L (hodgeStar1 R L ρ)
        (boxFacePlus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc) =
        if hlt : (p.1.2 ν).val + 1 < L ν then
          (hodgeSign (insert ν p.1.1.1) : R) * ρ (boxCofaceFwd p ν hν hlt)
        else 0 := by
      by_cases hlt : (p.1.2 ν).val + 1 < L ν
      · rw [dif_pos hlt]
        have hEq : boxFacePlus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc =
            (boxHodgeCell L (k := 3) (by omega) (boxCofaceFwd p ν hν hlt)).1 := by
          refine boxCell_ext hDirErase fun α => ?_
          by_cases hαν : α = ν
          · subst hαν; simp [boxFacePlus, boxStep, boxHodgeCell, boxCofaceFwd, hν]
          · by_cases hαp : α ∈ p.1.1.1 <;> simp [boxFacePlus, boxStep, boxHodgeCell, boxCofaceFwd, hαν, hαp]
        have hInt : IsColdIntCell L (boxFacePlus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc) :=
          hEq ▸ (boxHodgeCell L (k := 3) (by omega) (boxCofaceFwd p ν hν hlt)).2
        unfold extendColdZero; rw [dif_pos hInt]
        have hSub : (⟨boxFacePlus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc, hInt⟩ : ColdIntCell L 1) =
            boxHodgeCell L (k := 3) (by omega) (boxCofaceFwd p ν hν hlt) := Subtype.ext hEq
        rw [hSub, hodgeStar1_apply]; rfl
      · rw [dif_neg hlt]; unfold extendColdZero
        refine dif_neg fun hInt => ?_
        have hνNot : ν ∉ (boxFacePlus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc).1.1.1 :=
          Finset.notMem_erase ν _
        have hBound := (hInt ν hνNot).2
        simp [boxFacePlus, boxStep, boxHodgeCell, hν] at hBound
        omega
    -- Negative face `boxFaceMinus (★p) ν` corresponds to `boxCofaceBack p ν` iff `0 < (p.x ν).val`.
    have hMinus : extendColdZero R L (hodgeStar1 R L ρ)
        (boxFaceMinus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc) =
        if hpos : 0 < (p.1.2 ν).val then
          (hodgeSign (insert ν p.1.1.1) : R) * ρ (boxCofaceBack p ν hν hpos)
        else 0 := by
      by_cases hpos : 0 < (p.1.2 ν).val
      · rw [dif_pos hpos]
        have hEq : boxFaceMinus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc =
            (boxHodgeCell L (k := 3) (by omega) (boxCofaceBack p ν hν hpos)).1 := by
          refine boxCell_ext hDirErase fun α => ?_
          by_cases hαν : α = ν
          · subst hαν; simp [boxFaceMinus, boxHodgeCell, boxCofaceBack, hν]; omega
          · by_cases hαp : α ∈ p.1.1.1 <;> simp [boxFaceMinus, boxHodgeCell, boxCofaceBack, hαν, hαp]
        have hInt : IsColdIntCell L (boxFaceMinus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc) :=
          hEq ▸ (boxHodgeCell L (k := 3) (by omega) (boxCofaceBack p ν hν hpos)).2
        unfold extendColdZero; rw [dif_pos hInt]
        have hSub : (⟨boxFaceMinus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc, hInt⟩ : ColdIntCell L 1) =
            boxHodgeCell L (k := 3) (by omega) (boxCofaceBack p ν hν hpos) := Subtype.ext hEq
        rw [hSub, hodgeStar1_apply]; rfl
      · rw [dif_neg hpos]; unfold extendColdZero
        refine dif_neg fun hInt => ?_
        have hνNot : ν ∉ (boxFaceMinus (boxHodgeCell L (k := 2) (by omega) p).1 ν hνc).1.1.1 :=
          Finset.notMem_erase ν _
        have hBound := (hInt ν hνNot).1
        simp [boxFaceMinus, boxHodgeCell, hν] at hBound
        omega
    rw [hPlus, hMinus]
    have hSignInt := orientSign_hodge_intertwine p.1.1.1 ν hν
    rw [p.1.1.2] at hSignInt
    have hSignR : (orientSign ν p.1.1.1ᶜ : R) * (hodgeSign (insert ν p.1.1.1) : R) =
        (hodgeSign p.1.1.1 : R) * (orientSign ν (insert ν p.1.1.1) : R) := by
      have hC := congrArg (Int.cast (R := R)) hSignInt
      push_cast at hC; simpa using hC
    change (orientSign ν p.1.1.1ᶜ : R) * _ = _
    split_ifs <;> linear_combination
      (by first | exact ρ (boxCofaceFwd p ν hν ‹_›) | exact (0 : R) : R) * hSignR -
      (by first | exact ρ (boxCofaceBack p ν hν ‹_›) | exact (0 : R) : R) * hSignR
  · have hνc : ν ∉ (boxHodgeCell L (k := 2) (by omega) p).1.1.1.1 := by
      simpa [boxHodgeCell] using hν
    rw [dif_neg hνc, dif_neg hν, mul_zero]

/-- Cold-BC gauge transformation preserves interior support: for any cold-interior 0-cochain `χ`,
`d₀ (extendColdZero χ)` vanishes on all boundary 1-cells of `Λ_{L+1}`. -/
lemma bd0_extendColdZero_eq_zero_of_not_coldInt (R : Type*) [CommRing R] (L : Fin 4 → ℕ)
    (χ : ColdIntCell L 0 → R) {e : BoxCell (boxDualL L) 1} (he : ¬ IsColdIntCell L e) :
    bd R (boxDualL L) 0 (extendColdZero R L χ) e = 0 := by
  unfold IsColdIntCell at he; push Not at he
  rcases he with ⟨α, hαe, hOut⟩
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμ : μ ∈ e.1.1.1
  · rw [dif_pos hμ]
    have hne : α ≠ μ := fun h => hαe (h ▸ hμ)
    have hNotP : ¬ IsColdIntCell L (boxFacePlus e μ hμ) := fun hP => by
      have hα0 : α ∉ (boxFacePlus e μ hμ).1.1.1 := fun h => hαe (Finset.mem_of_mem_erase h)
      have hB := hP α hα0
      simp only [boxFacePlus, boxStep_ne _ _ hne] at hB
      rcases lt_or_ge (e.1.2 α).val 1 with h1 | h2
      · omega
      · exact absurd hB.2 (not_lt.mpr (hOut h2))
    have hNotM : ¬ IsColdIntCell L (boxFaceMinus e μ hμ) := fun hM => by
      have hα0 : α ∉ (boxFaceMinus e μ hμ).1.1.1 := fun h => hαe (Finset.mem_of_mem_erase h)
      have hB := hM α hα0
      simp only [boxFaceMinus] at hB
      rcases lt_or_ge (e.1.2 α).val 1 with h1 | h2
      · omega
      · exact absurd hB.2 (not_lt.mpr (hOut h2))
    simp [extendColdZero, hNotP, hNotM]
  · rw [dif_neg hμ]

/-- Bijection between `BCochain (ZMod N) L 3` and cold-interior 1-cochains `ColdIntCell L 1 → ZMod N`
via `hodgeStar1`. -/
def hodgeStar1Equiv (L : Fin 4 → ℕ) (N : ℕ) :
    BCochain (ZMod N) L 3 ≃ (ColdIntCell L 1 → ZMod N) where
  toFun := hodgeStar1 (ZMod N) L
  invFun B c := (hodgeSign c.1.1.1 : ZMod N) * B (boxHodgeCell L (k := 3) (by omega) c)
  left_inv ρ := funext fun c => by
    simp only [hodgeStar1_apply, ← mul_assoc]
    have hSq : (hodgeSign c.1.1.1 : ZMod N) * (hodgeSign c.1.1.1 : ZMod N) = 1 := by
      have h := congrArg (Int.cast (R := ZMod N)) (hodgeSign_sq c.1.1.1); push_cast at h; exact h
    rw [hSq, one_mul]
  right_inv B := funext fun q => by
    unfold hodgeStar1
    set c := (boxHodgeCell L (k := 3) (by omega)).symm q
    have hq : boxHodgeCell L (k := 3) (by omega) c = q := (boxHodgeCell L (k := 3) (by omega)).apply_symm_apply q
    dsimp only
    rw [hq, ← mul_assoc]
    have hSq : (hodgeSign c.1.1.1 : ZMod N) * (hodgeSign c.1.1.1 : ZMod N) = 1 := by
      have h := congrArg (Int.cast (R := ZMod N)) (hodgeSign_sq c.1.1.1); push_cast at h; exact h
    rw [hSq, one_mul]

end CellularHodge

/-! ### 3. Cold-BC Dual Model, 't Hooft Disorder Loops & Exact All-`N`, All-`β` Finite-Box Duality -/

section ColdDualModel

/-- Cold-BC 4D `ℤ_N` Villain Boltzmann weight on the dual box `Λ_{L+1}` (boundary links fixed to `0`). -/
def znColdDualWeight (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (B : ColdIntCell L 1 → ZMod N) : ℝ :=
  ∏ q : ColdIntCell L 2, znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1)

lemma znColdDualWeight_pos (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (B : ColdIntCell L 1 → ZMod N) : 0 < znColdDualWeight L N β B :=
  Finset.prod_pos fun _ _ => znVillainWeight_pos hβ _

/-- Normalized cold-BC 4D `ℤ_N` Villain partition function on the dual box `Λ_{L+1}`. -/
def znColdDualZ (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  ((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1) *
    ∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B

lemma znColdDualZ_pos (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    0 < znColdDualZ L N β := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  exact mul_pos (by positivity) (Finset.sum_pos (fun B _ => znColdDualWeight_pos L N hβ B) ⟨0, Finset.mem_univ _⟩)

/-- Cold-BC 't Hooft magnetic disorder-loop expectation `⟨V_D⟩_{Λ_{L+1}, cold, β}` obtained by
shifting `(dB)_q ↦ (dB)_q + D_q` on the dual defect 2-cochain `D : ColdIntCell L 2 → ZMod N`. -/
def znColdThooftExpect (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (D : ColdIntCell L 2 → ZMod N) : ℝ :=
  (∑ B : ColdIntCell L 1 → ZMod N,
    ∏ q : ColdIntCell L 2,
      znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 + D q)) /
  (∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B)

/-- Cold-BC Wilson-loop expectation `⟨W_J⟩_{Λ_{L+1}, cold, β}` on the dual box `Λ_{L+1}`
(all boundary links fixed to `0 ∈ ZMod N`). -/
def znColdWilsonExpect (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (J : ColdIntCell L 1 → ZMod N) : ℂ :=
  (∑ B : ColdIntCell L 1 → ZMod N,
    (∏ e : ColdIntCell L 1, znChar N (J e) (B e)) * (znColdDualWeight L N β B : ℂ)) /
  ((∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B : ℝ) : ℂ)

def znColdWilsonExpectRe (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (J : ColdIntCell L 1 → ZMod N) : ℝ :=
  (znColdWilsonExpect L N β J).re

/-- Exact cold-BC gauge invariance of the 't Hooft Boltzmann weight under `B ↦ B + d₀ χ`. -/
theorem znColdThooft_weight_gauge_inv (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (D : ColdIntCell L 2 → ZMod N) (χ : ColdIntCell L 0 → ZMod N)
    (B : ColdIntCell L 1 → ZMod N) :
    let B' : ColdIntCell L 1 → ZMod N := fun e => B e + bd (ZMod N) (boxDualL L) 0 (extendColdZero (ZMod N) L χ) e.1
    (∏ q : ColdIntCell L 2,
      znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B') q.1 + D q)) =
    (∏ q : ColdIntCell L 2,
      znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 + D q)) := by
  intro B'
  have hExt : extendColdZero (ZMod N) L B' =
      extendColdZero (ZMod N) L B + bd (ZMod N) (boxDualL L) 0 (extendColdZero (ZMod N) L χ) := by
    ext e; simp only [extendColdZero, Pi.add_apply, B']
    by_cases he : IsColdIntCell L e
    · simp [he]
    · simp [he, bd0_extendColdZero_eq_zero_of_not_coldInt (ZMod N) L χ he]
  rw [hExt, map_add, bd_comp_bd, add_zero]

/-- **Exact Homology-Class Surface Independence (`D ↦ D + d₁ η`):**
shifting the dual defect surface `D` by any cold-interior coboundary `d₁ η` leaves
`znColdThooftExpect L N β` identically unchanged. -/
theorem znColdThooftExpect_surface_indep (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (D : ColdIntCell L 2 → ZMod N) (η : ColdIntCell L 1 → ZMod N) :
    znColdThooftExpect L N β (fun q => D q + bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L η) q.1) =
      znColdThooftExpect L N β D := by
  have hNum : (∑ B : ColdIntCell L 1 → ZMod N, ∏ q : ColdIntCell L 2,
      znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 +
        (D q + bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L η) q.1))) =
      ∑ B : ColdIntCell L 1 → ZMod N, ∏ q : ColdIntCell L 2,
        znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 + D q) := by
    refine Fintype.sum_equiv (Equiv.addRight η) _ _ fun B => Finset.prod_congr rfl fun q _ => ?_
    have hExt : extendColdZero (ZMod N) L (B + η) =
        extendColdZero (ZMod N) L B + extendColdZero (ZMod N) L η := by
      ext e; unfold extendColdZero; by_cases he : IsColdIntCell L e <;> simp [he]
    change znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 +
        (D q + bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L η) q.1)) =
      znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L (B + η)) q.1 + D q)
    rw [hExt, map_add, Pi.add_apply]; congr 1; ring
  unfold znColdThooftExpect; rw [hNum]

/-- **Exact Mod-`N` Periodicity (`D_ℤ ↦ D_ℤ + N k`):** shifting an integer-valued dual surface
lift by any multiple of `N` leaves `znColdThooftExpect` identically unchanged. -/
theorem znColdThooftExpect_int_mod_N (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (D k : ColdIntCell L 2 → ℤ) :
    znColdThooftExpect L N β (fun q => ((D q + (N : ℤ) * k q : ℤ) : ZMod N)) =
      znColdThooftExpect L N β (fun q => ((D q : ℤ) : ZMod N)) := by
  congr 1; funext q; simp

/-- Dual cold-BC defect 2-cochain `Σ = dualDefectOfSurface S` associated to a primal spanning
2-cochain `S : BCochain (ZMod N) L 2`. -/
def dualDefectOfSurface (L : Fin 4 → ℕ) (N : ℕ) (S : BCochain (ZMod N) L 2) :
    ColdIntCell L 2 → ZMod N :=
  fun q =>
    let p := (boxHodgeCell L (k := 2) (by omega)).symm q
    (hodgeSign p.1.1.1 : ZMod N) * S p

private lemma znVillainWeight_neg_hodgeSign {N : ℕ} [NeZero N] (β : ℝ) (I : Finset (Fin 4))
    (x : ZMod N) :
    znVillainWeight N β (-(hodgeSign I : ZMod N) * x) = znVillainWeight N β x := by
  have hCases : hodgeSign I = 1 ∨ hodgeSign I = -1 := by
    have hSq := hodgeSign_sq I
    have h : (hodgeSign I - 1) * (hodgeSign I + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h with h1 | h2 <;> [left; right] <;> linarith
  rcases hCases with h | h <;> rw [h]
  · rw [Int.cast_one, neg_mul, one_mul, znVillainWeight_neg]
  · rw [Int.cast_neg, Int.cast_one, neg_neg, one_mul]

/-- Exact equality between the shifted cold-BC dual sum and the primal dual coclosed sum. -/
lemma sum_coldDual_shifted_eq_primal_dual (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (N : ℕ) [NeZero N] (β : ℝ) (S : BCochain (ZMod N) L 2) :
    (∑ B : ColdIntCell L 1 → ZMod N,
      ∏ q : ColdIntCell L 2,
        znVillainWeight N β
          (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 + dualDefectOfSurface L N S q)) =
      (N : ℝ) ^ Fintype.card (BoxCell L 4) *
        ∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter
            (fun r => bdAdj (ZMod N) L 1 r = -(bdAdj (ZMod N) L 1 S)),
          ∏ p : BoxCell L 2, znVillainWeight N β (r p) := by
  rw [← (hodgeStar1Equiv L N).sum_comp]
  have hTerm : ∀ ρ : BCochain (ZMod N) L 3,
      (∏ q : ColdIntCell L 2,
        znVillainWeight N β
          (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L (hodgeStar1Equiv L N ρ)) q.1 +
            dualDefectOfSurface L N S q)) =
      ∏ p : BoxCell L 2, znVillainWeight N β (bdAdj (ZMod N) L 2 ρ p - S p) := fun ρ => by
    rw [← (boxHodgeCell L (k := 2) (by omega)).prod_comp]
    refine Finset.prod_congr rfl fun p _ => ?_
    change znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L (hodgeStar1 (ZMod N) L ρ))
        (boxHodgeCell L (k := 2) (by omega) p).1 + dualDefectOfSurface L N S (boxHodgeCell L (k := 2) (by omega) p)) = _
    rw [bd_extendColdZero_hodgeStar1 (ZMod N) L ρ p]
    have hD : dualDefectOfSurface L N S (boxHodgeCell L (k := 2) (by omega) p) =
        (hodgeSign p.1.1.1 : ZMod N) * S p := by
      unfold dualDefectOfSurface; dsimp only
      rw [(boxHodgeCell L (k := 2) (by omega)).symm_apply_apply]
    rw [hD, show -(hodgeSign p.1.1.1 : ZMod N) * bdAdj (ZMod N) L 2 ρ p +
        (hodgeSign p.1.1.1 : ZMod N) * S p =
        -(hodgeSign p.1.1.1 : ZMod N) * (bdAdj (ZMod N) L 2 ρ p - S p) by ring,
      znVillainWeight_neg_hodgeSign]
  simp_rw [hTerm]
  rw [sum_over_bdAdj2_eq L N (fun r => ∏ p : BoxCell L 2, znVillainWeight N β (r p - S p))]
  congr 1
  refine Finset.sum_bij (fun r _ => r - S) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_sub, (Finset.mem_filter.mp hr).2, zero_sub]
  · intro r₁ _ r₂ _ h; exact sub_left_inj.mp h
  · intro r' hr'
    refine ⟨r' + S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right r' S⟩
    rw [map_add, (Finset.mem_filter.mp hr').2, neg_add_cancel]

/-- **Exact All-`N`, All-`β` Finite-Box Partition-Function Self-Duality (`∀ N ≥ 1`, `∀ β > 0`):**
on every 4D box `Λ_L` (`∀ μ, 1 ≤ L_μ`),
`znFreeZ L N β * N^{c_4} = √(1 / (2π β))^{c_2} * N^{c_3} * znColdDualZ L N (znDualBeta N β)`. -/
theorem znFreeZ_exact_duality (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    znFreeZ L N β * (N : ℝ) ^ Fintype.card (BoxCell L 4) =
      (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) *
        (N : ℝ) ^ Fintype.card (BoxCell L 3) * znColdDualZ L N (znDualBeta N β) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h0 := sum_coldDual_shifted_eq_primal_dual L N (znDualBeta N β) 0
  simp only [dualDefectOfSurface, Pi.zero_apply, mul_zero, add_zero, map_zero, neg_zero] at h0
  rw [znFreeZ_eq_dual_zmod L N hβ]
  unfold znColdDualZ znColdDualWeight
  rw [card_coldIntCell L (k := 3) (by omega), h0]
  have hCancel : (N : ℝ) ^ Fintype.card (BoxCell L 3) * ((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 3) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hNne, one_pow]
  calc (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) *
        (∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0),
          ∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p)) *
        (N : ℝ) ^ Fintype.card (BoxCell L 4)
      = (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) *
          ((N : ℝ) ^ Fintype.card (BoxCell L 3) * ((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 3)) *
          ((N : ℝ) ^ Fintype.card (BoxCell L 4) *
            ∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0),
              ∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p)) := by rw [hCancel]; ring
    _ = _ := by ring

/-- **Exact All-`N`, All-`β` Finite-Box Free-BC Wilson ↔ Cold-BC 't Hooft Duality:**
for EVERY box `Λ_L` (`∀ μ, 1 ≤ L_μ`), EVERY `N ≥ 1`, EVERY `β > 0`, and EVERY spanning 2-cochain
`S : BCochain (ZMod N) L 2` with boundary current `J = d₁* S`,
`znColdThooftExpect L N β (dualDefectOfSurface L N S) = znFreeWilsonExpectRe L N (znDualBeta N β) J`. -/
theorem znColdThooftExpect_eq_znFreeWilsonExpectRe (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (S : BCochain (ZMod N) L 2) :
    znColdThooftExpect L N β (dualDefectOfSurface L N S) =
      znFreeWilsonExpectRe L N (znDualBeta N β) (bdAdj (ZMod N) L 1 S) := by
  have hNpos : (0 : ℝ) < (N : ℝ) ^ Fintype.card (BoxCell L 4) :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) _
  have hNum := sum_coldDual_shifted_eq_primal_dual L N β S
  have hDen := sum_coldDual_shifted_eq_primal_dual L N β 0
  simp only [dualDefectOfSurface, Pi.zero_apply, mul_zero, add_zero, map_zero, neg_zero] at hDen
  rw [znFreeWilsonExpectRe_eq_dual_zmod L N (znDualBeta_pos hβ) (bdAdj (ZMod N) L 1 S),
    znDualBeta_involutive hβ]
  unfold znColdThooftExpect znColdDualWeight
  rw [hNum, hDen, mul_div_mul_left _ _ hNpos.ne']

/-- Reverse direction (involution): free-BC Wilson at `β` equals cold-BC 't Hooft at `β*_N`. -/
theorem znFreeWilsonExpectRe_eq_znColdThooftExpect (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (S : BCochain (ZMod N) L 2) :
    znFreeWilsonExpectRe L N β (bdAdj (ZMod N) L 1 S) =
      znColdThooftExpect L N (znDualBeta N β) (dualDefectOfSurface L N S) := by
  rw [znColdThooftExpect_eq_znFreeWilsonExpectRe L N (znDualBeta_pos hβ) S, znDualBeta_involutive hβ]

end ColdDualModel

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
