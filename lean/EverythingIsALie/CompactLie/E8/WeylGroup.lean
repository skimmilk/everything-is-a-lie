/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.E7.TorusOrthogonality

/-!
# Concrete Rank-8 Exceptional `E₈` Unimodular Lattice, `240` Roots, and Weyl Group `W(E₈)`

Constructs the concrete `E₈` weight/root lattice `P(E₈) = Q(E₈) ≅ ℤ⁸`, Bourbaki Cartan matrix
`CartanMatrix.E₈`, even unimodular inverse Gram matrix `e8Gram = C_{E₈}⁻¹`, trivial center
`e8RootLattice_eq_top` (`P(E₈)/Q(E₈) ≃+ PUnit`), orthogonal `E₇ × SU(2)` Schur-complement
decomposition `2 · ⟨x, y⟩_{E₈} = ⟨x₇, y₇⟩_{E₇} + q(x) q(y)`, all `240` roots
(`1_{+2} ⊕ 56_{+1} ⊕ 126_0 ⊕ 56_{-1} ⊕ 1_{-2}`) with exact norm-2 characterization, and the
concrete Weyl group `E8Weyl ⊂ GL₈(ℤ)` with `-1 ∈ W(E₈)` and orbit–stabilizer bijection
`E8CosetIdx × E7Weyl ≃ E8Weyl` proving `|W(E₈)| = 240 × 2903040 = 696729600`.
-/

namespace EverythingIsALie.CompactLie.E8
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E7
open scoped Matrix BigOperators
noncomputable section

/-! ### 1. `E₈` Unimodular Weight/Root Lattice `P(E₈) = Q(E₈) ≅ ℤ⁸` and Trivial Center -/

/-- Bourbaki `E₈` Cartan matrix and even unimodular inverse Gram matrix `e8Gram = C_{E₈}⁻¹`. -/
def e8Cartan : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![2, 0, -1, 0, 0, 0, 0, 0], ![0, 2, 0, -1, 0, 0, 0, 0], ![-1, 0, 2, -1, 0, 0, 0, 0],
    ![0, -1, -1, 2, -1, 0, 0, 0], ![0, 0, 0, -1, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]
def e8Gram : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![4, 5, 7, 10, 8, 6, 4, 2], ![5, 8, 10, 15, 12, 9, 6, 3], ![7, 10, 14, 20, 16, 12, 8, 4],
    ![10, 15, 20, 30, 24, 18, 12, 6], ![8, 12, 16, 24, 20, 15, 10, 5], ![6, 9, 12, 18, 15, 12, 8, 4],
    ![4, 6, 8, 12, 10, 8, 6, 3], ![2, 3, 4, 6, 5, 4, 3, 2]]

theorem e8Cartan_eq_mathlib : e8Cartan = CartanMatrix.E₈ := by decide
theorem e8Gram_mul_e8Cartan : e8Gram * e8Cartan = (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide
theorem e8Cartan_mul_e8Gram : e8Cartan * e8Gram = (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide

/-- Evenness of the `E₈` lattice quadratic form: `2 ∣ xᵀ e8Gram x` for all `x ∈ ℤ⁸`. -/
theorem e8Gram_even (x : Fin 8 → ℤ) : (2 : ℤ) ∣ x ⬝ᵥ (e8Gram *ᵥ x) := by
  refine ⟨2 * x 0 * x 0 + 4 * x 1 * x 1 + 7 * x 2 * x 2 + 15 * x 3 * x 3 + 10 * x 4 * x 4 +
      6 * x 5 * x 5 + 3 * x 6 * x 6 + x 7 * x 7 +
      5 * x 0 * x 1 + 7 * x 0 * x 2 + 10 * x 0 * x 3 + 8 * x 0 * x 4 + 6 * x 0 * x 5 + 4 * x 0 * x 6 + 2 * x 0 * x 7 +
      10 * x 1 * x 2 + 15 * x 1 * x 3 + 12 * x 1 * x 4 + 9 * x 1 * x 5 + 6 * x 1 * x 6 + 3 * x 1 * x 7 +
      20 * x 2 * x 3 + 16 * x 2 * x 4 + 12 * x 2 * x 5 + 8 * x 2 * x 6 + 4 * x 2 * x 7 +
      24 * x 3 * x 4 + 18 * x 3 * x 5 + 12 * x 3 * x 6 + 6 * x 3 * x 7 +
      15 * x 4 * x 5 + 10 * x 4 * x 6 + 5 * x 4 * x 7 + 8 * x 5 * x 6 + 4 * x 5 * x 7 + 3 * x 6 * x 7, ?_⟩
  simp [e8Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring

/-- Simple roots `α₀, …, α₇`, simple coroots, highest root `ω₇`, and root lattice `Q(E₈)`. -/
def e8SimpleRoot (i : Fin 8) : Fin 8 → ℤ := fun j => e8Cartan i j
def e8SimpleCoroots (i : Fin 8) : Fin 8 → ℤ := Pi.single i 1
def e8Omega7 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]
def e8RootLattice : AddSubgroup (Fin 8 → ℤ) := AddSubgroup.closure (Set.range e8SimpleRoot)

/-- **Unimodularity / Trivial Center of `E₈`:** `Q(E₈) = P(E₈)`, so `Z(E₈) ≅ P(E₈)/Q(E₈) = {1}`. -/
theorem e8RootLattice_eq_top : e8RootLattice = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  have hsym : ∀ a b : Fin 8, e8Cartan a b = e8Cartan b a := by intro a b; fin_cases a <;> fin_cases b <;> decide
  have hdecomp : c = ∑ k : Fin 8, (e8Gram *ᵥ c) k • e8SimpleRoot k := by
    ext j; have hm := congrFun (congrArg (· *ᵥ c) e8Cartan_mul_e8Gram) j
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hm
    simpa [e8SimpleRoot, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, hsym] using hm.symm
  rw [hdecomp]
  exact sum_mem fun k _ => zsmul_mem (AddSubgroup.subset_closure (show e8SimpleRoot k ∈ Set.range e8SimpleRoot from ⟨k, rfl⟩)) _

/-- Canonical trivial center isomorphism `P(E₈) / Q(E₈) ≃+ PUnit`. -/
def e8CenterEquiv : ((Fin 8 → ℤ) ⧸ e8RootLattice) ≃+ PUnit where
  toFun _ := PUnit.unit; invFun _ := 0; right_inv _ := rfl; map_add' _ _ := rfl
  left_inv x := QuotientAddGroup.induction_on x fun c =>
    ((QuotientAddGroup.eq_zero_iff c).mpr (by rw [e8RootLattice_eq_top]; trivial)).symm

/-! ### 2. Orthogonal `E₇ × SU(2)` Schur-Complement Decomposition and All `240` Roots -/

/-- Projection `P(E₈) → P(E₇)`, `SU(2)` charge `q(c) = ⟨c, ω₇⟩`, and inverse reconstruction. -/
def e8Proj7 (c : Fin 8 → ℤ) : Fin 7 → ℤ := fun i => c i.castSucc
def e8ChargeQ (c : Fin 8 → ℤ) : ℤ := 2 * c 0 + 3 * c 1 + 4 * c 2 + 6 * c 3 + 5 * c 4 + 4 * c 5 + 3 * c 6 + 2 * c 7
def e8FromE7Q (x : Fin 7 → ℤ) (q : ℤ) : Fin 8 → ℤ :=
  Fin.snoc x ((q - (2 * x 0 + 3 * x 1 + 4 * x 2 + 6 * x 3 + 5 * x 4 + 4 * x 5 + 3 * x 6)) / 2)
lemma e8ChargeQ_eq_dot (c : Fin 8 → ℤ) : e8ChargeQ c = c ⬝ᵥ (e8Gram *ᵥ e8Omega7) := by
  simp [e8ChargeQ, e8Gram, e8Omega7, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
lemma e8FromE7Q_proj_charge (c : Fin 8 → ℤ) : e8FromE7Q (e8Proj7 c) (e8ChargeQ c) = c := by
  ext i; refine Fin.lastCases ?_ (fun k => by simp [e8FromE7Q, e8Proj7]) i
  rw [e8FromE7Q, Fin.snoc_last]; simp only [e8Proj7, e8ChargeQ]
  change (2 * c 0 + 3 * c 1 + 4 * c 2 + 6 * c 3 + 5 * c 4 + 4 * c 5 + 3 * c 6 + 2 * c 7 -
    (2 * c 0 + 3 * c 1 + 4 * c 2 + 6 * c 3 + 5 * c 4 + 4 * c 5 + 3 * c 6)) / 2 = c 7; omega
lemma e8Proj7_chargeQ_injective {a b : Fin 8 → ℤ} (h7 : e8Proj7 a = e8Proj7 b) (hq : e8ChargeQ a = e8ChargeQ b) : a = b := by
  rw [← e8FromE7Q_proj_charge a, ← e8FromE7Q_proj_charge b, h7, hq]
lemma e8Proj7_add (x y : Fin 8 → ℤ) : e8Proj7 (x + y) = e8Proj7 x + e8Proj7 y := rfl
lemma e8Proj7_smul (a : ℤ) (x : Fin 8 → ℤ) : e8Proj7 (a • x) = a • e8Proj7 x := rfl
lemma e8ChargeQ_add (x y : Fin 8 → ℤ) : e8ChargeQ (x + y) = e8ChargeQ x + e8ChargeQ y := by simp [e8ChargeQ]; ring
lemma e8ChargeQ_smul (a : ℤ) (x : Fin 8 → ℤ) : e8ChargeQ (a • x) = a * e8ChargeQ x := by simp [e8ChargeQ]; ring
lemma e8ChargeQ_mod2 (c : Fin 8 → ℤ) : ((e8ChargeQ c : ℤ) : ZMod 2) = e7CenterCharge (e8Proj7 c) := by
  rw [← sub_eq_zero]; change (((e8ChargeQ c : ℤ) : ZMod 2) - ((c 1 + c 4 + c 6 : ℤ) : ZMod 2)) = 0
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨c 0 + c 1 + 2 * c 2 + 3 * c 3 + 2 * c 4 + 2 * c 5 + c 6 + c 7, by simp [e8ChargeQ]; ring⟩
lemma e8Proj7_e8FromE7Q (x : Fin 7 → ℤ) (q : ℤ) : e8Proj7 (e8FromE7Q x q) = x := by ext i; simp [e8Proj7, e8FromE7Q]
lemma e8FromE7Q_inj_left (q : ℤ) : Function.Injective (fun x : Fin 7 → ℤ => e8FromE7Q x q) :=
  fun _ _ h => by simpa [e8Proj7_e8FromE7Q] using congrArg e8Proj7 h
lemma e8ChargeQ_e8FromE7Q {x : Fin 7 → ℤ} {q : ℤ} (h : ((q : ℤ) : ZMod 2) = e7CenterCharge x) :
    e8ChargeQ (e8FromE7Q x q) = q := by
  have hdvd : (2 : ℤ) ∣ q - (2 * x 0 + 3 * x 1 + 4 * x 2 + 6 * x 3 + 5 * x 4 + 4 * x 5 + 3 * x 6) := by
    have h0 : ((q - (x 1 + x 4 + x 6) : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [h]; change ((x 1 + x 4 + x 6 : ℤ) : ZMod 2) - _ = 0; push_cast; ring
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0; push_cast at ht
    exact ⟨t - (x 0 + x 1 + 2 * x 2 + 3 * x 3 + 2 * x 4 + 2 * x 5 + x 6), by linarith⟩
  have hmul : 2 * e8FromE7Q x q 7 = q - (2 * x 0 + 3 * x 1 + 4 * x 2 + 6 * x 3 + 5 * x 4 + 4 * x 5 + 3 * x 6) := by
    change 2 * e8FromE7Q x q (Fin.last 7) = _; rw [e8FromE7Q, Fin.snoc_last]; exact Int.mul_ediv_cancel' hdvd
  have hi (i : Fin 7) : e8FromE7Q x q i.castSucc = x i := by simp [e8FromE7Q]
  have hq : e8ChargeQ (e8FromE7Q x q) = 2 * x 0 + 3 * x 1 + 4 * x 2 + 6 * x 3 + 5 * x 4 + 4 * x 5 + 3 * x 6 + 2 * e8FromE7Q x q 7 := by
    simp only [e8ChargeQ, show (0 : Fin 8) = (0 : Fin 7).castSucc from rfl, show (1 : Fin 8) = (1 : Fin 7).castSucc from rfl,
      show (2 : Fin 8) = (2 : Fin 7).castSucc from rfl, show (3 : Fin 8) = (3 : Fin 7).castSucc from rfl,
      show (4 : Fin 8) = (4 : Fin 7).castSucc from rfl, show (5 : Fin 8) = (5 : Fin 7).castSucc from rfl,
      show (6 : Fin 8) = (6 : Fin 7).castSucc from rfl, hi]
  linarith

/-- Orthogonal `E₇ × SU(2)` Schur-complement identity `2 · ⟨x, y⟩_{E₈} = ⟨x₇, y₇⟩_{E₇} + q(x) q(y)`. -/
lemma e8Gram_schur (x y : Fin 8 → ℤ) :
    2 * (x ⬝ᵥ (e8Gram *ᵥ y)) = (e8Proj7 x ⬝ᵥ (e7Gram *ᵥ e8Proj7 y)) + e8ChargeQ x * e8ChargeQ y := by
  simp [e8Gram, e7Gram, e8Proj7, e8ChargeQ, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_seven]; ring

lemma e7Gram_pos_def (x : Fin 7 → ℤ) : 0 ≤ x ⬝ᵥ (e7Gram *ᵥ x) ∧ (x ⬝ᵥ (e7Gram *ᵥ x) = 0 ↔ x = 0) := by
  have hsc := e7Gram_schur x x; have h6 := e6Gram_pos_def (e7Proj6 x); have hq : 0 ≤ e7ChargeQ x * e7ChargeQ x := mul_self_nonneg _
  refine ⟨by linarith [h6.1], ⟨fun h0 => ?_, fun hx => by simp [hx]⟩⟩
  rw [h0, mul_zero] at hsc
  exact e7Proj6_chargeQ_injective (h6.2.mp (by linarith [h6.1])) ((show e7ChargeQ x = 0 by nlinarith [h6.1]).trans (by decide))

lemma e8Gram_pos_def (x : Fin 8 → ℤ) : 0 ≤ x ⬝ᵥ (e8Gram *ᵥ x) ∧ (x ⬝ᵥ (e8Gram *ᵥ x) = 0 ↔ x = 0) := by
  have hsc := e8Gram_schur x x; have h7 := e7Gram_pos_def (e8Proj7 x); have hq : 0 ≤ e8ChargeQ x * e8ChargeQ x := mul_self_nonneg _
  refine ⟨by linarith [h7.1], ⟨fun h0 => ?_, fun hx => by simp [hx]⟩⟩
  rw [h0, mul_zero] at hsc
  exact e8Proj7_chargeQ_injective (h7.2.mp (by linarith [h7.1])) ((show e8ChargeQ x = 0 by nlinarith [h7.1]).trans (by decide))

/-- Explicit `240` roots of `E₈` (`1_{+2} ⊕ 56_{+1} ⊕ 126_0 ⊕ 56_{-1} ⊕ 1_{-2}`), split into `120` positive + `120` negative. -/
def e8RootsP1List : List (Fin 8 → ℤ) := e7Weights56List.map fun μ => e8FromE7Q μ 1
def e8Roots0List : List (Fin 8 → ℤ) := e7RootsList.map fun α => e8FromE7Q α 0
def e8RootsM1List : List (Fin 8 → ℤ) := e7Weights56List.map fun μ => e8FromE7Q μ (-1)
def e8RootsList : List (Fin 8 → ℤ) := [e8Omega7] ++ e8RootsP1List ++ e8Roots0List ++ e8RootsM1List ++ [-e8Omega7]
def e8PosRootsList : List (Fin 8 → ℤ) := [e8Omega7] ++ e8RootsP1List ++ (e7PosRootsList.map fun α => e8FromE7Q α 0)
def e8NegRootsList : List (Fin 8 → ℤ) := [-e8Omega7] ++ e8RootsM1List ++ (e7NegRootsList.map fun α => e8FromE7Q α 0)
def e8Roots : Finset (Fin 8 → ℤ) := e8RootsList.toFinset
def e8PosRoots : Finset (Fin 8 → ℤ) := e8PosRootsList.toFinset
def e8NegRoots : Finset (Fin 8 → ℤ) := e8NegRootsList.toFinset

lemma e8ChargeQ_omega7 : e8ChargeQ e8Omega7 = 2 := by decide
lemma e8ChargeQ_neg_omega7 : e8ChargeQ (-e8Omega7) = -2 := by decide
lemma e8ChargeQ_rootsP1 {α : Fin 8 → ℤ} (h : α ∈ e8RootsP1List) : e8ChargeQ α = 1 := by
  obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp h; exact e8ChargeQ_e8FromE7Q (by rw [(e7Weights56_props μ (List.mem_toFinset.mpr hμ)).2]; decide)
lemma e8ChargeQ_roots0 {α : Fin 8 → ℤ} (h : α ∈ e8Roots0List) : e8ChargeQ α = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h; exact e8ChargeQ_e8FromE7Q (by rw [(e7_root_and_weight_cards.2.2.2.2.2.2.1 a (List.mem_toFinset.mpr ha)).2]; decide)
lemma e8ChargeQ_rootsM1 {α : Fin 8 → ℤ} (h : α ∈ e8RootsM1List) : e8ChargeQ α = -1 := by
  obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp h; exact e8ChargeQ_e8FromE7Q (by rw [(e7Weights56_props μ (List.mem_toFinset.mpr hμ)).2]; decide)
lemma e8ChargeQ_pos0 {α : Fin 8 → ℤ} (h : α ∈ e7PosRootsList.map fun a => e8FromE7Q a 0) : e8ChargeQ α = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact e8ChargeQ_roots0 (List.mem_map_of_mem (List.mem_toFinset.mp (show a ∈ e7Roots by rw [← e7_root_and_weight_cards.2.2.2.2.1]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr ha))))
lemma e8ChargeQ_neg0 {α : Fin 8 → ℤ} (h : α ∈ e7NegRootsList.map fun a => e8FromE7Q a 0) : e8ChargeQ α = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact e8ChargeQ_roots0 (List.mem_map_of_mem (List.mem_toFinset.mp (show a ∈ e7Roots by rw [← e7_root_and_weight_cards.2.2.2.2.1]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha))))

private lemma nodup_append_q {L₁ L₂ : List (Fin 8 → ℤ)} (q : ℤ) (h₁ : L₁.Nodup) (h₂ : L₂.Nodup)
    (h1q : ∀ a ∈ L₁, e8ChargeQ a ≠ q) (h2q : ∀ b ∈ L₂, e8ChargeQ b = q) : (L₁ ++ L₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun a ha b hb hab => h1q a ha ((congrArg e8ChargeQ hab).trans (h2q b hb))⟩

private lemma nodup_append3_q {L₁ L₂ L₃ : List (Fin 8 → ℤ)} (q₁ q₂ q₃ : ℤ)
    (h₁ : L₁.Nodup) (h₂ : L₂.Nodup) (h₃ : L₃.Nodup)
    (hq₁ : ∀ a ∈ L₁, e8ChargeQ a = q₁) (hq₂ : ∀ a ∈ L₂, e8ChargeQ a = q₂) (hq₃ : ∀ a ∈ L₃, e8ChargeQ a = q₃)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) : (L₁ ++ L₂ ++ L₃).Nodup :=
  nodup_append_q q₃ (nodup_append_q q₂ h₁ h₂ (fun a ha => (hq₁ a ha).symm ▸ h12) hq₂) h₃
    (fun a ha => by rcases List.mem_append.mp ha with ha | ha; exact (hq₁ a ha).symm ▸ h13; exact (hq₂ a ha).symm ▸ h23) hq₃

lemma e8RootsList_nodup : e8RootsList.Nodup := by
  have h123 : ([e8Omega7] ++ e8RootsP1List ++ e8Roots0List).Nodup :=
    nodup_append3_q 2 1 0 (List.nodup_singleton _) (e7Weights56List_nodup.map (e8FromE7Q_inj_left 1)) (e7RootsList_nodup.map (e8FromE7Q_inj_left 0))
      (fun _ h => by rw [List.mem_singleton.mp h, e8ChargeQ_omega7]) (fun _ => e8ChargeQ_rootsP1) (fun _ => e8ChargeQ_roots0) (by decide) (by decide) (by decide)
  have h123_ge : ∀ a ∈ [e8Omega7] ++ e8RootsP1List ++ e8Roots0List, 0 ≤ e8ChargeQ a := fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha; · rw [List.mem_singleton.mp ha, e8ChargeQ_omega7]; norm_num
      · rw [e8ChargeQ_rootsP1 ha]; norm_num
    · rw [e8ChargeQ_roots0 ha]
  have h4 := nodup_append_q (-1) h123 (e7Weights56List_nodup.map (e8FromE7Q_inj_left (-1)))
    (fun a ha => by linarith [h123_ge a ha]) (fun _ => e8ChargeQ_rootsM1)
  exact nodup_append_q (-2) h4 (List.nodup_singleton _)
    (fun a ha => by rcases List.mem_append.mp ha with ha | ha; · linarith [h123_ge a ha]
                    · rw [e8ChargeQ_rootsM1 ha]; decide)
    (fun _ h => by rw [List.mem_singleton.mp h, e8ChargeQ_neg_omega7])

lemma e8PosRootsList_nodup : e8PosRootsList.Nodup :=
  nodup_append3_q 2 1 0 (List.nodup_singleton _) (e7Weights56List_nodup.map (e8FromE7Q_inj_left 1)) (e7PosRootsList_nodup.map (e8FromE7Q_inj_left 0))
    (fun _ h => by rw [List.mem_singleton.mp h, e8ChargeQ_omega7]) (fun _ => e8ChargeQ_rootsP1) (fun _ => e8ChargeQ_pos0) (by decide) (by decide) (by decide)

lemma e8NegRootsList_nodup : e8NegRootsList.Nodup :=
  nodup_append3_q (-2) (-1) 0 (List.nodup_singleton _) (e7Weights56List_nodup.map (e8FromE7Q_inj_left (-1))) (e7NegRootsList_nodup.map (e8FromE7Q_inj_left 0))
    (fun _ h => by rw [List.mem_singleton.mp h, e8ChargeQ_neg_omega7]) (fun _ => e8ChargeQ_rootsM1) (fun _ => e8ChargeQ_neg0) (by decide) (by decide) (by decide)

theorem card_e8Roots : e8Roots.card = 240 := by
  rw [e8Roots, List.toFinset_card_of_nodup e8RootsList_nodup, e8RootsList, e8RootsP1List, e8Roots0List, e8RootsM1List]
  simp [show e7Weights56List.length = 56 by rw [← List.toFinset_card_of_nodup e7Weights56List_nodup]; exact card_e7Weights56,
    show e7RootsList.length = 126 by rw [← List.toFinset_card_of_nodup e7RootsList_nodup]; exact e7_root_and_weight_cards.1]
theorem card_e8PosRoots : e8PosRoots.card = 120 := by
  rw [e8PosRoots, List.toFinset_card_of_nodup e8PosRootsList_nodup, e8PosRootsList, e8RootsP1List]
  simp [show e7Weights56List.length = 56 by rw [← List.toFinset_card_of_nodup e7Weights56List_nodup]; exact card_e7Weights56,
    show e7PosRootsList.length = 63 by rw [← List.toFinset_card_of_nodup e7PosRootsList_nodup]; exact e7_root_and_weight_cards.2.1]
theorem card_e8NegRoots : e8NegRoots.card = 120 := by
  rw [e8NegRoots, List.toFinset_card_of_nodup e8NegRootsList_nodup, e8NegRootsList, e8RootsM1List]
  simp [show e7Weights56List.length = 56 by rw [← List.toFinset_card_of_nodup e7Weights56List_nodup]; exact card_e7Weights56,
    show e7NegRootsList.length = 63 by rw [← List.toFinset_card_of_nodup e7NegRootsList_nodup]; exact e7_root_and_weight_cards.2.2.1]

/-- **Exact Norm-2 Classification of `E₈` Roots:** `xᵀ e8Gram x = 2 ↔ x ∈ e8Roots`. -/
theorem e8_mem_roots_of_norm2 (x : Fin 8 → ℤ) : x ⬝ᵥ (e8Gram *ᵥ x) = 2 ↔ x ∈ e8Roots := by
  constructor
  · intro hn
    have hsc := e8Gram_schur x x; rw [hn] at hsc; have hnn := (e7Gram_pos_def (e8Proj7 x)).1
    have hq : e8ChargeQ x = -2 ∨ e8ChargeQ x = -1 ∨ e8ChargeQ x = 0 ∨ e8ChargeQ x = 1 ∨ e8ChargeQ x = 2 := by
      have hle : e8ChargeQ x * e8ChargeQ x ≤ 4 := by linarith
      have hb : -2 ≤ e8ChargeQ x ∧ e8ChargeQ x ≤ 2 := ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩; omega
    rw [← e8FromE7Q_proj_charge x, e8Roots, List.mem_toFinset, e8RootsList]
    rcases hq with hq | hq | hq | hq | hq
    · rw [(e7Gram_pos_def (e8Proj7 x)).2.mp (by rw [hq] at hsc; linarith), hq, show e8FromE7Q 0 (-2) = -e8Omega7 by decide]; simp
    · rw [hq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_toFinset.mp (e7_mem_weights56_of_norm3 (by rw [hq] at hsc; linarith)))))
    · rw [hq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_toFinset.mp (e7_mem_roots_of_norm4 (by rw [hq] at hsc; linarith))))))
    · rw [hq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_toFinset.mp (e7_mem_weights56_of_norm3 (by rw [hq] at hsc; linarith)))))))
    · rw [(e7Gram_pos_def (e8Proj7 x)).2.mp (by rw [hq] at hsc; linarith), hq, show e8FromE7Q 0 2 = e8Omega7 by decide]; simp
  · intro hx
    have hsc := e8Gram_schur x x; rw [e8Roots, List.mem_toFinset, e8RootsList] at hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · simp only [List.mem_singleton] at h; subst h; decide
          · have hq := e8ChargeQ_rootsP1 h; obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp h
            rw [hq, e8Proj7_e8FromE7Q, (e7Weights56_props μ (List.mem_toFinset.mpr hμ)).1] at hsc; linarith
        · have hq := e8ChargeQ_roots0 h; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
          rw [hq, e8Proj7_e8FromE7Q, (e7_root_and_weight_cards.2.2.2.2.2.2.1 a (List.mem_toFinset.mpr ha)).1] at hsc; linarith
      · have hq := e8ChargeQ_rootsM1 h; obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp h
        rw [hq, e8Proj7_e8FromE7Q, (e7Weights56_props μ (List.mem_toFinset.mpr hμ)).1] at hsc; linarith
    · simp only [List.mem_singleton] at h; subst h; decide

/-! ### 3. Concrete Rank-8 Weyl Group `W(E₈)` (`|W(E₈)| = 696729600 = 240 × 2903040`) -/

/-- **Concrete Rank-8 Weyl Group `W(E₈) ⊂ GL₈(ℤ)`:** the full `e8Gram`-orthogonal group on `ℤ⁸`. -/
@[ext] structure E8Weyl where
  val : Matrix (Fin 8) (Fin 8) ℤ
  orth : valᵀ * e8Gram * val = e8Gram
instance : DecidableEq E8Weyl := fun a b => decidable_of_iff (a.val = b.val) ⟨E8Weyl.ext, congrArg E8Weyl.val⟩

private lemma e8Gram_det_ne_zero : e8Gram.det ≠ 0 := by
  intro h0; have hm := congrArg Matrix.det e8Gram_mul_e8Cartan
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hm; norm_num at hm
private lemma e8Weyl_det_pm1 (M : E8Weyl) : M.val.det = 1 ∨ M.val.det = -1 := by
  have hd : M.val.det * e8Gram.det * M.val.det = e8Gram.det := by simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det M.orth
  exact Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.mp ((mul_eq_zero.mp (show (M.val.det * M.val.det - 1) * e8Gram.det = 0 by linarith)).resolve_right e8Gram_det_ne_zero))
private lemma e8Weyl_det_sq (M : E8Weyl) : M.val.det * M.val.det = 1 := by rcases e8Weyl_det_pm1 M with h | h <;> simp [h]

instance : Group E8Weyl where
  one := ⟨1, by decide⟩
  mul A B := ⟨A.val * B.val, by have h := congrArg (fun X => B.valᵀ * X * B.val) A.orth; simpa [Matrix.transpose_mul, Matrix.mul_assoc, B.orth] using h⟩
  inv A := ⟨A.val.det • A.val.adjugate, by
    have hR : A.val * (A.val.det • A.val.adjugate) = 1 := by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, e8Weyl_det_sq A, one_smul]
    have h := congrArg (fun X => (A.val.det • A.val.adjugate)ᵀ * X * (A.val.det • A.val.adjugate)) A.orth
    have hL : (A.val.det • A.val.adjugate)ᵀ * (A.valᵀ * e8Gram * A.val) * (A.val.det • A.val.adjugate) = e8Gram := by
      calc _ = (A.val * (A.val.det • A.val.adjugate))ᵀ * e8Gram * (A.val * (A.val.det • A.val.adjugate)) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = e8Gram := by rw [hR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact h.symm.trans hL⟩
  mul_assoc A B C := E8Weyl.ext (Matrix.mul_assoc A.val B.val C.val)
  one_mul A := E8Weyl.ext (Matrix.one_mul A.val); mul_one A := E8Weyl.ext (Matrix.mul_one A.val)
  inv_mul_cancel A := E8Weyl.ext <| by change (A.val.det • A.val.adjugate) * A.val = 1; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, e8Weyl_det_sq A, one_smul]

def e8WeylSign : E8Weyl →* ℤˣ where
  toFun M := if M.val.det = 1 then 1 else -1
  map_one' := by change (if (1 : Matrix (Fin 8) (Fin 8) ℤ).det = 1 then (1 : ℤˣ) else -1) = 1; simp
  map_mul' A B := by
    change (if (A.val * B.val).det = 1 then (1 : ℤˣ) else -1) = (if A.val.det = 1 then (1 : ℤˣ) else -1) * (if B.val.det = 1 then (1 : ℤˣ) else -1)
    rw [Matrix.det_mul]; rcases e8Weyl_det_pm1 A with hA | hA <;> rcases e8Weyl_det_pm1 B with hB | hB <;> simp [hA, hB]

instance e8MulAction : MulAction E8Weyl (Fin 8 → ℤ) where
  smul M c := M.val *ᵥ c; one_smul c := Matrix.one_mulVec c; mul_smul A B c := (Matrix.mulVec_mulVec c A.val B.val).symm

lemma e8Gram_smul_dot (M : E8Weyl) (x y : Fin 8 → ℤ) : (M • x) ⬝ᵥ (e8Gram *ᵥ (M • y)) = x ⬝ᵥ (e8Gram *ᵥ y) := by
  change (M.val *ᵥ x) ⬝ᵥ (e8Gram *ᵥ (M.val *ᵥ y)) = _
  rw [Matrix.dotProduct_mulVec, show (M.val *ᵥ x) ᵥ* e8Gram = (x ᵥ* M.valᵀ) ᵥ* e8Gram by rw [Matrix.vecMul_transpose],
    Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, M.orth, ← Matrix.dotProduct_mulVec]
lemma e8Weyl_mem_roots (M : E8Weyl) {α : Fin 8 → ℤ} (hα : α ∈ e8Roots) : M • α ∈ e8Roots :=
  (e8_mem_roots_of_norm2 _).mp (by rw [e8Gram_smul_dot, (e8_mem_roots_of_norm2 α).mpr hα])

/-- The eight simple reflections `s₀, …, s₇ ∈ W(E₈)` (`det = -1`) and central inversion `-1 ∈ W(E₈)`. -/
def e8ReflMat (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if j = k then e8Cartan k i else 0
def e8Refl (k : Fin 8) : E8Weyl := ⟨e8ReflMat k, by fin_cases k <;> decide⟩
lemma e8Refl_det (k : Fin 8) : (e8Refl k).val.det = -1 := by
  change (e8ReflMat k).det = -1; rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Equiv.Perm.coe_one, id_eq, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), show e8ReflMat k k k = -1 by fin_cases k <;> decide,
      Finset.prod_eq_one fun i hi => by simp [e8ReflMat, (Finset.mem_erase.mp hi).1], mul_one]
  · intro σ _ hσ; suffices h0 : ∏ i : Fin 8, e8ReflMat k (σ i) i = 0 by simp [h0]
    obtain ⟨j, hj⟩ : ∃ j : Fin 8, σ j ≠ j := by by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    by_cases hjk : j = k
    · subst hjk; exact Finset.prod_eq_zero (Finset.mem_univ (σ j)) (by simp [e8ReflMat, hj, show σ (σ j) ≠ σ j from fun h => hj (σ.injective h)])
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e8ReflMat, hj, hjk])
  · intro h; exact (h (Finset.mem_univ 1)).elim
lemma e8Refl_sign (k : Fin 8) : e8WeylSign (e8Refl k) = -1 := by simp [e8WeylSign, e8Refl_det k]
lemma e8Refl_mulVec (k : Fin 8) (c : Fin 8 → ℤ) : (e8Refl k) • c = c - c k • e8SimpleRoot k := by
  ext i; change ∑ j : Fin 8, e8ReflMat k i j * c j = c i - c k * e8Cartan k i
  simp only [e8ReflMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']; ring

def e8NegOne : E8Weyl := ⟨-1, by simp⟩
theorem e8_neg_one_mem_weyl : ∃ M : E8Weyl, M.val = -1 := ⟨e8NegOne, rfl⟩
lemma e8NegOne_smul (c : Fin 8 → ℤ) : e8NegOne • c = -c := by
  change (-1 : Matrix (Fin 8) (Fin 8) ℤ) *ᵥ c = -c; rw [Matrix.neg_mulVec, Matrix.one_mulVec]

/-! ### 4. Stabilizer `W(E₇) ≅ Stab_{W(E₈)}(ω₇)` and Orbit–Stabilizer Bijection (`|W(E₈)| = 696729600`) -/

def e8StabAct (A : E7Weyl) (c : Fin 8 → ℤ) : Fin 8 → ℤ := e8FromE7Q (A • e8Proj7 c) (e8ChargeQ c)
lemma e8Proj7_stabAct (A : E7Weyl) (c : Fin 8 → ℤ) : e8Proj7 (e8StabAct A c) = A • e8Proj7 c := e8Proj7_e8FromE7Q _ _
lemma e8ChargeQ_stabAct (A : E7Weyl) (c : Fin 8 → ℤ) : e8ChargeQ (e8StabAct A c) = e8ChargeQ c :=
  e8ChargeQ_e8FromE7Q <| by rw [e7Weyl_center_mulVec A, ← e8ChargeQ_mod2 c]
private lemma e8StabAct_add (A : E7Weyl) (x y : Fin 8 → ℤ) : e8StabAct A (x + y) = e8StabAct A x + e8StabAct A y :=
  e8Proj7_chargeQ_injective (by rw [e8Proj7_add, e8Proj7_stabAct, e8Proj7_stabAct, e8Proj7_stabAct, e8Proj7_add]; exact Matrix.mulVec_add A.val _ _) (by rw [e8ChargeQ_add, e8ChargeQ_stabAct, e8ChargeQ_stabAct, e8ChargeQ_stabAct, e8ChargeQ_add])
private lemma e8StabAct_smul (A : E7Weyl) (a : ℤ) (x : Fin 8 → ℤ) : e8StabAct A (a • x) = a • e8StabAct A x :=
  e8Proj7_chargeQ_injective (by rw [e8Proj7_smul, e8Proj7_stabAct, e8Proj7_stabAct, e8Proj7_smul]; exact Matrix.mulVec_smul A.val a _) (by rw [e8ChargeQ_smul, e8ChargeQ_stabAct, e8ChargeQ_stabAct, e8ChargeQ_smul])
private lemma e8StabAct_sum {ι : Type*} (A : E7Weyl) (s : Finset ι) (f : ι → Fin 8 → ℤ) : e8StabAct A (∑ i ∈ s, f i) = ∑ i ∈ s, e8StabAct A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact e8Proj7_chargeQ_injective (by rw [Finset.sum_empty, Finset.sum_empty, e8Proj7_stabAct, show e8Proj7 0 = 0 from rfl]; exact Matrix.mulVec_zero A.val) (by rw [Finset.sum_empty, Finset.sum_empty, e8ChargeQ_stabAct])
  | insert a t ha ih => rw [Finset.sum_insert ha, e8StabAct_add, ih, Finset.sum_insert ha]
def e8StabMat (A : E7Weyl) : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => e8StabAct A (Pi.single j 1) i
lemma e8StabMat_mulVec (A : E7Weyl) (c : Fin 8 → ℤ) : e8StabMat A *ᵥ c = e8StabAct A c := by
  have hc : c = ∑ j : Fin 8, c j • (Pi.single j (1 : ℤ) : Fin 8 → ℤ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hc, Matrix.mulVec_sum]
  conv_rhs => rw [hc, e8StabAct_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, e8StabAct_smul]; congr 1; ext i; simp [e8StabMat, Matrix.mulVec_single]
def e8Stab (A : E7Weyl) : E8Weyl where
  val := e8StabMat A
  orth := by
    ext i j
    have hdot (x y : Fin 8 → ℤ) : x ⬝ᵥ (((e8StabMat A)ᵀ * e8Gram * e8StabMat A) *ᵥ y) = x ⬝ᵥ (e8Gram *ᵥ y) := by
      have h2 : 2 * (x ⬝ᵥ (((e8StabMat A)ᵀ * e8Gram * e8StabMat A) *ᵥ y)) = 2 * (x ⬝ᵥ (e8Gram *ᵥ y)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          e8Gram_schur, e8Gram_schur, e8StabMat_mulVec, e8StabMat_mulVec, e8Proj7_stabAct, e8Proj7_stabAct, e8ChargeQ_stabAct, e8ChargeQ_stabAct, e7Gram_smul_dot]
      linarith
    simpa [Matrix.mulVec_single, dotProduct_single] using hdot (Pi.single i 1) (Pi.single j 1)
lemma e8Stab_smul (A : E7Weyl) (c : Fin 8 → ℤ) : (e8Stab A) • c = e8StabAct A c := e8StabMat_mulVec A c
lemma e8Stab_fix_omega7 (A : E7Weyl) : (e8Stab A) • e8Omega7 = e8Omega7 :=
  e8Proj7_chargeQ_injective (by rw [e8Stab_smul, e8Proj7_stabAct, show e8Proj7 e8Omega7 = 0 by decide]; exact Matrix.mulVec_zero A.val) (by rw [e8Stab_smul, e8ChargeQ_stabAct])
lemma e8Stab_injective : Function.Injective e8Stab := fun A B h => E7Weyl.ext <| by
  ext i j
  have hcol := congrArg (fun M : E8Weyl => e8Proj7 (M • (Pi.single j.castSucc (1 : ℤ) : Fin 8 → ℤ))) h
  simp only [e8Stab_smul, e8Proj7_stabAct, show e8Proj7 (Pi.single j.castSucc (1 : ℤ) : Fin 8 → ℤ) = Pi.single j 1 by ext k; simp [e8Proj7, Pi.single_apply, Fin.castSucc_inj]] at hcol
  have hi : (A.val *ᵥ Pi.single j (1 : ℤ)) i = (B.val *ᵥ Pi.single j (1 : ℤ)) i := congrFun hcol i
  simpa [Matrix.mulVec_single] using hi

lemma e8Weyl_eq_stab_of_fix_omega7 {N : E8Weyl} (hN : N • e8Omega7 = e8Omega7) : ∃ A : E7Weyl, N = e8Stab A := by
  have hq (c : Fin 8 → ℤ) : e8ChargeQ (N • c) = e8ChargeQ c := calc
    e8ChargeQ (N • c) = (N • c) ⬝ᵥ (e8Gram *ᵥ e8Omega7) := e8ChargeQ_eq_dot _
    _ = (N • c) ⬝ᵥ (e8Gram *ᵥ (N • e8Omega7)) := by rw [hN]
    _ = c ⬝ᵥ (e8Gram *ᵥ e8Omega7) := e8Gram_smul_dot N c e8Omega7
    _ = e8ChargeQ c := (e8ChargeQ_eq_dot c).symm
  have hcol7 (i : Fin 7) : N.val i.castSucc 7 = 0 := by
    have h7 := congrFun hN i.castSucc
    have h1 : (N • e8Omega7) i.castSucc = N.val i.castSucc 7 := by
      change (N.val *ᵥ e8Omega7) i.castSucc = _; simp [e8Omega7, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1] at h7; exact h7.trans (by fin_cases i <;> decide)
  let Aval : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j => N.val i.castSucc j.castSucc
  have hproj (c : Fin 8 → ℤ) : e8Proj7 (N • c) = Aval *ᵥ e8Proj7 c := by
    ext i; change (N.val *ᵥ c) i.castSucc = _
    simp only [Matrix.mulVec, dotProduct, Aval, Matrix.of_apply, e8Proj7, Fin.sum_univ_eight, Fin.sum_univ_seven, hcol7 i, zero_mul, add_zero]; rfl
  have hAorth : Avalᵀ * e7Gram * Aval = e7Gram := by
    ext i j
    have hdot (x y : Fin 7 → ℤ) : x ⬝ᵥ ((Avalᵀ * e7Gram * Aval) *ᵥ y) = x ⬝ᵥ (e7Gram *ᵥ y) := by
      let cx : Fin 8 → ℤ := Fin.snoc x 0; let cy : Fin 8 → ℤ := Fin.snoc y 0
      have h1 : (Aval *ᵥ x) ⬝ᵥ (e7Gram *ᵥ (Aval *ᵥ y)) = x ⬝ᵥ (e7Gram *ᵥ y) := by
        have hs1 := e8Gram_schur (N • cx) (N • cy); have hs2 := e8Gram_schur cx cy
        rw [e8Gram_smul_dot, hq cx, hq cy, hproj cx, hproj cy, show e8Proj7 cx = x by ext k; simp [e8Proj7, cx],
          show e8Proj7 cy = y by ext k; simp [e8Proj7, cy]] at hs1
        rw [show e8Proj7 cx = x by ext k; simp [e8Proj7, cx], show e8Proj7 cy = y by ext k; simp [e8Proj7, cy]] at hs2; linarith
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; exact h1
    simpa [Matrix.mulVec_single, dotProduct_single] using hdot (Pi.single i 1) (Pi.single j 1)
  refine ⟨⟨Aval, hAorth⟩, E8Weyl.ext ?_⟩; ext r j
  have hcol : N • (Pi.single j (1 : ℤ) : Fin 8 → ℤ) = (e8Stab ⟨Aval, hAorth⟩) • (Pi.single j (1 : ℤ) : Fin 8 → ℤ) :=
    e8Proj7_chargeQ_injective (by rw [hproj, e8Stab_smul, e8Proj7_stabAct]; rfl) (by rw [hq, e8Stab_smul, e8ChargeQ_stabAct])
  have hr : (N.val *ᵥ Pi.single j (1 : ℤ)) r = ((e8Stab ⟨Aval, hAorth⟩).val *ᵥ Pi.single j (1 : ℤ)) r := congrFun hcol r
  simpa [Matrix.mulVec_single] using hr

/-- Coset index `E8CosetIdx` of size `2 × (1 + 56 + (27 + 36)) = 240` for the `W(E₈)/W(E₇)` orbit of `ω₇`. -/
abbrev E8CosetIdx := Bool × (Unit ⊕ (Bool × (Unit ⊕ Fin 27)) ⊕ (Fin 27 ⊕ Fin 36))

private def e6Omega5 : Fin 6 → ℤ := ![0, 0, 0, 0, 0, 1]
private def e6Alpha5 : Fin 6 → ℤ := ![0, 0, 0, 0, -1, 2]
private def e6Word : List (Fin 6) → E6Weyl | [] => 1 | k :: ks => e6Refl k * e6Word ks
private def e6WordAct : List (Fin 6) → (Fin 6 → ℤ) → (Fin 6 → ℤ)
  | [], v => v | k :: ks, v => let u := e6WordAct ks v; u - u k • e6SimpleRoot k
private lemma e6Word_smul (w : List (Fin 6)) (v : Fin 6 → ℤ) : e6Word w • v = e6WordAct w v := by
  induction w with | nil => simp [e6Word, e6WordAct] | cons k ks ih => rw [e6Word, mul_smul, ih, e6Refl_mulVec]; rfl

private def e6BarWords : Fin 27 → List (Fin 6) :=
  ![[], [5], [4, 5], [3, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5], [2, 1, 3, 4, 5], [0, 2, 3, 4, 5],
    [0, 2, 1, 3, 4, 5], [3, 2, 1, 3, 4, 5], [3, 0, 2, 1, 3, 4, 5], [4, 3, 2, 1, 3, 4, 5],
    [2, 3, 0, 2, 1, 3, 4, 5], [4, 3, 0, 2, 1, 3, 4, 5], [5, 4, 3, 2, 1, 3, 4, 5],
    [4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 4, 3, 0, 2, 1, 3, 4, 5], [3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [5, 4, 2, 3, 0, 2, 1, 3, 4, 5], [1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]]

private def e6PosRootWords : Fin 36 → List (Fin 6) :=
  ![[], [4], [3, 4], [5, 4], [1, 3, 4], [2, 3, 4], [5, 3, 4], [2, 1, 3, 4], [5, 1, 3, 4],
    [0, 2, 3, 4], [5, 2, 3, 4], [4, 5, 3, 4], [0, 2, 1, 3, 4], [3, 2, 1, 3, 4], [5, 2, 1, 3, 4],
    [4, 5, 1, 3, 4], [5, 0, 2, 3, 4], [4, 5, 2, 3, 4], [3, 0, 2, 1, 3, 4], [5, 0, 2, 1, 3, 4],
    [4, 3, 2, 1, 3, 4], [5, 3, 2, 1, 3, 4], [4, 5, 2, 1, 3, 4], [3, 4, 5, 1, 3, 4],
    [4, 5, 0, 2, 3, 4], [3, 4, 5, 2, 3, 4], [2, 3, 0, 2, 1, 3, 4], [4, 3, 0, 2, 1, 3, 4],
    [5, 3, 0, 2, 1, 3, 4], [4, 5, 0, 2, 1, 3, 4], [3, 4, 5, 0, 2, 3, 4], [4, 2, 3, 0, 2, 1, 3, 4],
    [5, 2, 3, 0, 2, 1, 3, 4], [2, 3, 4, 5, 0, 2, 3, 4], [3, 4, 2, 3, 0, 2, 1, 3, 4],
    [1, 3, 4, 2, 3, 0, 2, 1, 3, 4]]

private def e8G56 : E8Weyl := e8Refl 7
private def e8GM2 : E8Weyl := e8NegOne * e8Refl 7 * e8Stab (e7NegOne * e7Refl 6) * e8Refl 7
private def e8GE6 : E8Weyl := e8NegOne * e8Refl 6 * e8Refl 5 * e8GM2
private def e8E7Coset : Bool × (Unit ⊕ Fin 27) → E7Weyl
  | (neg, Sum.inl ()) => if neg then e7NegOne else 1
  | (neg, Sum.inr i) => (if neg then e7NegOne else 1) * e7Stab (e6Word (e6BarWords i)) * e7Refl 6
private def e8Coset : E8CosetIdx → E8Weyl
  | (neg, Sum.inl ()) => if neg then e8NegOne else 1
  | (neg, Sum.inr (Sum.inl c56)) => (if neg then e8NegOne else 1) * e8Stab (e8E7Coset c56) * e8G56
  | (neg, Sum.inr (Sum.inr (Sum.inl i))) => (if neg then e8NegOne else 1) * e8Stab (e7Stab (e6Word (e6BarWords i))) * e8GM2
  | (neg, Sum.inr (Sum.inr (Sum.inr j))) => (if neg then e8NegOne else 1) * e8Stab (e7Stab (e6Word (e6PosRootWords j))) * e8GE6

private def e8E7Target : Bool × (Unit ⊕ Fin 27) → Fin 7 → ℤ
  | (false, Sum.inl ()) => e7Omega6 | (true, Sum.inl ()) => -e7Omega6
  | (false, Sum.inr i) => e7FromE6Q (e6WordAct (e6BarWords i) e6Omega5) 1
  | (true, Sum.inr i) => -(e7FromE6Q (e6WordAct (e6BarWords i) e6Omega5) 1)
private def e8CosetTarget : E8CosetIdx → Fin 8 → ℤ
  | (false, Sum.inl ()) => e8Omega7 | (true, Sum.inl ()) => -e8Omega7
  | (false, Sum.inr (Sum.inl c56)) => e8FromE7Q (e8E7Target c56) 1 | (true, Sum.inr (Sum.inl c56)) => -(e8FromE7Q (e8E7Target c56) 1)
  | (false, Sum.inr (Sum.inr (Sum.inl i))) => e8FromE7Q (e7FromE6Q (e6WordAct (e6BarWords i) e6Omega5) (-2)) 0
  | (true, Sum.inr (Sum.inr (Sum.inl i))) => -(e8FromE7Q (e7FromE6Q (e6WordAct (e6BarWords i) e6Omega5) (-2)) 0)
  | (false, Sum.inr (Sum.inr (Sum.inr j))) => e8FromE7Q (e7FromE6Q (e6WordAct (e6PosRootWords j) e6Alpha5) 0) 0
  | (true, Sum.inr (Sum.inr (Sum.inr j))) => -(e8FromE7Q (e7FromE6Q (e6WordAct (e6PosRootWords j) e6Alpha5) 0) 0)

private lemma e8E7Coset_smul (c56 : Bool × (Unit ⊕ Fin 27)) : e8E7Coset c56 • e7Omega6 = e8E7Target c56 := by
  rcases c56 with ⟨neg, ⟨⟩ | i⟩ <;> cases neg <;>
    simp [e8E7Coset, e8E7Target, e7NegOne_smul, mul_smul, show e7Refl 6 • e7Omega6 = ![0, 0, 0, 0, 0, 1, -1] by rw [e7Refl_mulVec]; decide,
      e7Stab_smul, e7StabAct, show e7Proj6 ![0, 0, 0, 0, 0, 1, -1] = e6Omega5 by decide, show e7ChargeQ ![0, 0, 0, 0, 0, 1, -1] = 1 by decide, e6Word_smul]

private lemma e8Coset_smul_omega7 (idx : E8CosetIdx) : e8Coset idx • e8Omega7 = e8CosetTarget idx := by
  have hg56 : e8G56 • e8Omega7 = ![0, 0, 0, 0, 0, 0, 1, -1] := by rw [e8G56, e8Refl_mulVec]; decide
  have hgM2 : e8GM2 • e8Omega7 = ![0, 0, 0, 0, 0, 1, -2, 1] := by
    have hstep : e8Stab (e7NegOne * e7Refl 6) • ![0, 0, 0, 0, 0, 0, 1, -1] = ![0, 0, 0, 0, 0, -1, 1, 1] := by
      rw [e8Stab_smul, e8StabAct, show e8Proj7 ![0, 0, 0, 0, 0, 0, 1, -1] = e7Omega6 by decide,
        show e8ChargeQ ![0, 0, 0, 0, 0, 0, 1, -1] = 1 by decide, mul_smul,
        show e7Refl 6 • e7Omega6 = ![0, 0, 0, 0, 0, 1, -1] by rw [e7Refl_mulVec]; decide, e7NegOne_smul]; decide
    simp only [e8GM2, mul_smul, show e8Refl 7 • e8Omega7 = ![0, 0, 0, 0, 0, 0, 1, -1] from hg56, hstep, e8Refl_mulVec, e8NegOne_smul]; decide
  have hgE6 : e8GE6 • e8Omega7 = ![0, 0, 0, 0, -1, 2, -1, 0] := by simp only [e8GE6, mul_smul, hgM2, e8Refl_mulVec, e8NegOne_smul]; decide
  rcases idx with ⟨neg, ⟨⟩ | c56 | (i | j)⟩ <;> cases neg <;>
    simp [e8Coset, e8CosetTarget, e8NegOne_smul, mul_smul, hg56, hgM2, hgE6, e8Stab_smul, e8StabAct, e7Stab_smul, e7StabAct,
      show e8Proj7 ![0, 0, 0, 0, 0, 0, 1, -1] = e7Omega6 by decide, show e8ChargeQ ![0, 0, 0, 0, 0, 0, 1, -1] = 1 by decide,
      show e7Proj6 (e8Proj7 ![0, 0, 0, 0, 0, 1, -2, 1]) = e6Omega5 by decide, show e7ChargeQ (e8Proj7 ![0, 0, 0, 0, 0, 1, -2, 1]) = -2 by decide,
      show e8ChargeQ ![0, 0, 0, 0, 0, 1, -2, 1] = 0 by decide, show e7Proj6 (e8Proj7 ![0, 0, 0, 0, -1, 2, -1, 0]) = e6Alpha5 by decide,
      show e7ChargeQ (e8Proj7 ![0, 0, 0, 0, -1, 2, -1, 0]) = 0 by decide, show e8ChargeQ ![0, 0, 0, 0, -1, 2, -1, 0] = 0 by decide,
      e8E7Coset_smul, e6Word_smul]

private lemma e6Key_inj : Function.Injective e6Key := fun _ _ h => by simp only [e6Key, Prod.mk.injEq] at h; ext k; fin_cases k <;> simp [h]
private lemma e6BarWords_inj {i j : Fin 27} (h : e6WordAct (e6BarWords i) e6Omega5 = e6WordAct (e6BarWords j) e6Omega5) : i = j :=
  (List.nodup_map_iff_inj_on (List.nodup_finRange 27)).mp (by decide : ((List.finRange 27).map fun k => e6Key (e6WordAct (e6BarWords k) e6Omega5)).Nodup) i (List.mem_finRange i) j (List.mem_finRange j) (congrArg e6Key h)
private lemma e6PosRootWords_inj {i j : Fin 36} (h : e6WordAct (e6PosRootWords i) e6Alpha5 = e6WordAct (e6PosRootWords j) e6Alpha5) : i = j :=
  (List.nodup_map_iff_inj_on (List.nodup_finRange 36)).mp (by decide : ((List.finRange 36).map fun k => e6Key (e6WordAct (e6PosRootWords k) e6Alpha5)).Nodup) i (List.mem_finRange i) j (List.mem_finRange j) (congrArg e6Key h)

private lemma e8E7Target_inj {a b : Bool × (Unit ⊕ Fin 27)} (h : e8E7Target a = e8E7Target b) : a = b := by
  have hbar_q : ∀ i : Fin 27, e7ChargeQ (e7FromE6Q (e6WordAct (e6BarWords i) e6Omega5) 1) = 1 := by decide
  have hq := congrArg e7ChargeQ h
  rcases a with ⟨na, ⟨⟩ | ia⟩ <;> rcases b with ⟨nb, ⟨⟩ | ib⟩ <;> cases na <;> cases nb
  all_goals simp only [e8E7Target, show ∀ x, e7ChargeQ (-x) = -e7ChargeQ x from fun x => by simpa using e7ChargeQ_smul (-1) x,
    show e7ChargeQ e7Omega6 = 3 by decide, hbar_q] at hq h ⊢
  all_goals try omega
  · exact congrArg (fun i => (false, Sum.inr i)) (e6BarWords_inj (by simpa [e7Proj6_e7FromE6Q] using congrArg e7Proj6 h))
  · exact congrArg (fun i => (true, Sum.inr i)) (e6BarWords_inj (by simpa [e7Proj6_e7FromE6Q] using congrArg e7Proj6 (neg_inj.mp h)))

private def e8CosetCharges : E8CosetIdx → ℤ × ℤ
  | (false, Sum.inl ()) => (2, 0) | (true, Sum.inl ()) => (-2, 0) | (false, Sum.inr (Sum.inl _)) => (1, 0)
  | (true, Sum.inr (Sum.inl _)) => (-1, 0) | (false, Sum.inr (Sum.inr (Sum.inl _))) => (0, -2)
  | (true, Sum.inr (Sum.inr (Sum.inl _))) => (0, 2) | (_, Sum.inr (Sum.inr (Sum.inr _))) => (0, 0)

private lemma e8CosetTarget_charges (idx : E8CosetIdx) :
    (e8ChargeQ (e8CosetTarget idx), if e8ChargeQ (e8CosetTarget idx) = 0 then e7ChargeQ (e8Proj7 (e8CosetTarget idx)) else 0) = e8CosetCharges idx := by
  have hq8_56 : ∀ c56 : Bool × (Unit ⊕ Fin 27), e8ChargeQ (e8FromE7Q (e8E7Target c56) 1) = 1 := by
    rintro ⟨neg, ⟨⟩ | i⟩ <;> cases neg
    · exact (by decide : e8ChargeQ (e8FromE7Q e7Omega6 1) = 1)
    · exact (by decide : e8ChargeQ (e8FromE7Q (-e7Omega6) 1) = 1)
    · exact (show ∀ k : Fin 27, e8ChargeQ (e8FromE7Q (e7FromE6Q (e6WordAct (e6BarWords k) e6Omega5) 1) 1) = 1 by decide) i
    · exact (show ∀ k : Fin 27, e8ChargeQ (e8FromE7Q (-(e7FromE6Q (e6WordAct (e6BarWords k) e6Omega5) 1)) 1) = 1 by decide) i
  rcases idx with ⟨neg, ⟨⟩ | c56 | (i | j)⟩ <;> cases neg <;>
    simp [e8CosetTarget, e8CosetCharges, show ∀ x, e8ChargeQ (-x) = -e8ChargeQ x from fun x => by simpa using e8ChargeQ_smul (-1) x,
      show ∀ x, e7ChargeQ (-x) = -e7ChargeQ x from fun x => by simpa using e7ChargeQ_smul (-1) x,
      show ∀ x, e8Proj7 (-x) = -e8Proj7 x from fun _ => rfl, e8ChargeQ_omega7, hq8_56, e8Proj7_e8FromE7Q,
      show ∀ k : Fin 27, e8ChargeQ (e8FromE7Q (e7FromE6Q (e6WordAct (e6BarWords k) e6Omega5) (-2)) 0) = 0 by decide,
      show ∀ k : Fin 27, e7ChargeQ (e7FromE6Q (e6WordAct (e6BarWords k) e6Omega5) (-2)) = -2 by decide,
      show ∀ k : Fin 36, e8ChargeQ (e8FromE7Q (e7FromE6Q (e6WordAct (e6PosRootWords k) e6Alpha5) 0) 0) = 0 by decide,
      show ∀ k : Fin 36, e7ChargeQ (e7FromE6Q (e6WordAct (e6PosRootWords k) e6Alpha5) 0) = 0 by decide]

private lemma e8Coset_orbit_inj {a b : E8CosetIdx} (h : e8Coset a • e8Omega7 = e8Coset b • e8Omega7) : a = b := by
  rw [e8Coset_smul_omega7, e8Coset_smul_omega7] at h
  have hc : e8CosetCharges a = e8CosetCharges b := by rw [← e8CosetTarget_charges a, ← e8CosetTarget_charges b, h]
  have hpos_e6 : ∀ j : Fin 36, e6WordAct (e6PosRootWords j) e6Alpha5 ∈ e6PosRootsList := fun j =>
    (List.mem_map_of_injective e6Key_inj).mp ((show ∀ k : Fin 36, e6Key (e6WordAct (e6PosRootWords k) e6Alpha5) ∈ e6PosRootsList.map e6Key by decide) j)
  have hneg_e6 : ∀ x ∈ e6PosRootsList, -x ∈ e6NegRootsList := fun x hx =>
    (List.mem_map_of_injective e6Key_inj).mp ((show ∀ y ∈ e6PosRootsList, e6Key (-y) ∈ e6NegRootsList.map e6Key by decide) x hx)
  have hpos_neg_ne (ja jb : Fin 36) (h6 : e6WordAct (e6PosRootWords ja) e6Alpha5 = -e6WordAct (e6PosRootWords jb) e6Alpha5) : False :=
    Finset.disjoint_left.mp e6_root_and_weight_cards.2.2.2.1 (List.mem_toFinset.mpr (hpos_e6 ja)) (h6 ▸ List.mem_toFinset.mpr (hneg_e6 _ (hpos_e6 jb)))
  rcases a with ⟨na, ⟨⟩ | ca | (ia | ja)⟩ <;> rcases b with ⟨nb, ⟨⟩ | cb | (ib | jb)⟩ <;> cases na <;> cases nb
  all_goals simp only [e8CosetCharges] at hc
  all_goals try exact absurd hc (by decide)
  all_goals try rfl
  · exact congrArg (fun c => (false, Sum.inr (Sum.inl c))) (e8E7Target_inj (by simpa [e8CosetTarget, e8Proj7_e8FromE7Q] using congrArg e8Proj7 h))
  · exact congrArg (fun c => (true, Sum.inr (Sum.inl c))) (e8E7Target_inj (by simpa [e8CosetTarget, e8Proj7_e8FromE7Q] using congrArg e8Proj7 (neg_inj.mp h)))
  · exact congrArg (fun i => (false, Sum.inr (Sum.inr (Sum.inl i)))) (e6BarWords_inj (by simpa [e8CosetTarget, e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q] using congrArg (fun v => e7Proj6 (e8Proj7 v)) h))
  · exact congrArg (fun i => (true, Sum.inr (Sum.inr (Sum.inl i)))) (e6BarWords_inj (by simpa [e8CosetTarget, e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q] using congrArg (fun v => e7Proj6 (e8Proj7 v)) (neg_inj.mp h)))
  · exact congrArg (fun j => (false, Sum.inr (Sum.inr (Sum.inr j)))) (e6PosRootWords_inj (by simpa [e8CosetTarget, e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q] using congrArg (fun v => e7Proj6 (e8Proj7 v)) h))
  · exact (hpos_neg_ne ja jb (by simpa [e8CosetTarget, e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q, show ∀ v, e8Proj7 (-v) = -e8Proj7 v from fun _ => rfl, show ∀ v, e7Proj6 (-v) = -e7Proj6 v from fun _ => rfl] using congrArg (fun v => e7Proj6 (e8Proj7 v)) h)).elim
  · exact (hpos_neg_ne jb ja (by simpa [e8CosetTarget, e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q, show ∀ v, e8Proj7 (-v) = -e8Proj7 v from fun _ => rfl, show ∀ v, e7Proj6 (-v) = -e7Proj6 v from fun _ => rfl] using congrArg (fun v => e7Proj6 (e8Proj7 v)) h.symm)).elim
  · exact congrArg (fun j => (true, Sum.inr (Sum.inr (Sum.inr j)))) (e6PosRootWords_inj (by simpa [e8CosetTarget, e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q] using congrArg (fun v => e7Proj6 (e8Proj7 v)) (neg_inj.mp h)))

private lemma e8Coset_orbit_surj {c : Fin 8 → ℤ} (hc : c ∈ e8Roots) : ∃ idx : E8CosetIdx, e8Coset idx • e8Omega7 = c := by
  have hbar_surj : ∀ x ∈ e6Weights27List, ∃ i : Fin 27, e6WordAct (e6BarWords i) e6Omega5 = -x := by
    have hsub : ∀ x ∈ e6Weights27List, e6Key (-x) ∈ (List.finRange 27).map fun i => e6Key (e6WordAct (e6BarWords i) e6Omega5) := by decide
    intro x hx; obtain ⟨i, _, hi⟩ := List.mem_map.mp (hsub x hx); exact ⟨i, e6Key_inj hi⟩
  have hpos_surj : ∀ a ∈ e6PosRootsList, ∃ j : Fin 36, e6WordAct (e6PosRootWords j) e6Alpha5 = a := by
    have hsub : ∀ a ∈ e6PosRootsList, e6Key a ∈ (List.finRange 36).map fun j => e6Key (e6WordAct (e6PosRootWords j) e6Alpha5) := by decide
    intro a ha; obtain ⟨j, _, hj⟩ := List.mem_map.mp (hsub a ha); exact ⟨j, e6Key_inj hj⟩
  have hneg_fromE6Q (x : Fin 6 → ℤ) (q : ℤ) (h : ((q : ℤ) : ZMod 3) = -e6CenterCharge x) : -e7FromE6Q x q = e7FromE6Q (-x) (-q) :=
    e7Proj6_chargeQ_injective (by ext k; simp [e7Proj6, e7FromE6Q]) <| by
      rw [show e7ChargeQ (-e7FromE6Q x q) = -e7ChargeQ (e7FromE6Q x q) by simpa using e7ChargeQ_smul (-1) _,
        e7ChargeQ_e7FromE6Q h, e7ChargeQ_e7FromE6Q (by push_cast; rw [map_neg, h])]
  have h56_surj : ∀ μ ∈ e7Weights56List, ∃ c56 : Bool × (Unit ⊕ Fin 27), e8E7Target c56 = μ := fun μ hμ => by
    rw [e7Weights56List] at hμ; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hμ
    rcases hμ with ((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl
    · exact ⟨(false, Sum.inl ()), rfl⟩
    · obtain ⟨i, hi⟩ := hbar_surj x hx; exact ⟨(false, Sum.inr i), by simp [e8E7Target, hi]⟩
    · obtain ⟨i, hi⟩ := hbar_surj x hx
      refine ⟨(true, Sum.inr i), ?_⟩
      simp only [e8E7Target, hi, hneg_fromE6Q (-x) 1 (by rw [map_neg, neg_neg, (e6Weights27_props x (List.mem_toFinset.mpr hx)).2]; rfl), neg_neg]
    · exact ⟨(true, Sum.inl ()), rfl⟩
  have hneg_fromE7Q (x : Fin 7 → ℤ) (q : ℤ) (h : ((q : ℤ) : ZMod 2) = e7CenterCharge x) : -e8FromE7Q x q = e8FromE7Q (-x) (-q) :=
    e8Proj7_chargeQ_injective (by ext k; simp [e8Proj7, e8FromE7Q]) <| by
      rw [show e8ChargeQ (-e8FromE7Q x q) = -e8ChargeQ (e8FromE7Q x q) by simpa using e8ChargeQ_smul (-1) _,
        e8ChargeQ_e8FromE7Q h, e8ChargeQ_e8FromE7Q (by push_cast; rw [map_neg, h])]
  rw [e8Roots, List.mem_toFinset, e8RootsList] at hc; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((rfl | hp1) | h0) | hm1) | rfl
  · exact ⟨(false, Sum.inl ()), e8Coset_smul_omega7 (false, Sum.inl ())⟩
  · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hp1; obtain ⟨c56, hc56⟩ := h56_surj μ hμ
    exact ⟨(false, Sum.inr (Sum.inl c56)), (e8Coset_smul_omega7 _).trans (by simp [e8CosetTarget, hc56])⟩
  · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp h0; rw [e7RootsList] at hα; simp only [List.mem_append] at hα
    rcases hα with (hα0 | hαp) | hαm
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα0
      rcases Finset.mem_union.mp (show a ∈ e6PosRoots ∪ e6NegRoots by rw [e6_root_and_weight_cards.2.2.2.2.1]; exact List.mem_toFinset.mpr ha) with hap | han
      · obtain ⟨j, hj⟩ := hpos_surj a (List.mem_toFinset.mp hap)
        exact ⟨(false, Sum.inr (Sum.inr (Sum.inr j))), (e8Coset_smul_omega7 _).trans (by simp [e8CosetTarget, hj])⟩
      · have hna : -a ∈ e6PosRootsList :=
          (List.mem_map_of_injective e6Key_inj).mp ((show ∀ x ∈ e6NegRootsList, e6Key (-x) ∈ e6PosRootsList.map e6Key by decide) a (List.mem_toFinset.mp han))
        obtain ⟨j, hj⟩ := hpos_surj (-a) hna
        refine ⟨(true, Sum.inr (Sum.inr (Sum.inr j))), (e8Coset_smul_omega7 _).trans ?_⟩
        have ha' : -a ∈ e6Roots := by rw [← e6_root_and_weight_cards.2.2.2.2.1]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr hna)
        have hce7 : e7CenterCharge (e7FromE6Q (-a) 0) = 0 :=
          (e7_root_and_weight_cards.2.2.2.2.2.2.1 _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.mp ha')))))).2
        simp only [e8CosetTarget, hj, hneg_fromE7Q _ 0 (by rw [hce7]; decide),
          hneg_fromE6Q (-a) 0 (by rw [map_neg, (e6_root_and_weight_cards.2.2.2.2.2.2.2.1 a (List.mem_toFinset.mpr ha)).2]; simp), neg_neg, neg_zero]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hαp; obtain ⟨i, hi⟩ := hbar_surj x hx
      refine ⟨(true, Sum.inr (Sum.inr (Sum.inl i))), (e8Coset_smul_omega7 _).trans ?_⟩
      have hce7 : e7CenterCharge (e7FromE6Q (-x) (-2)) = 0 :=
        (e7_root_and_weight_cards.2.2.2.2.2.2.1 _ (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hx)))).2
      simp only [e8CosetTarget, hi, hneg_fromE7Q _ 0 (by rw [hce7]; decide),
        hneg_fromE6Q (-x) (-2) (by rw [map_neg, (e6Weights27_props x (List.mem_toFinset.mpr hx)).2]; decide), neg_neg, neg_zero]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hαm; obtain ⟨i, hi⟩ := hbar_surj x hx
      exact ⟨(false, Sum.inr (Sum.inr (Sum.inl i))), (e8Coset_smul_omega7 _).trans (by simp [e8CosetTarget, hi])⟩
  · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hm1
    have hnm : -μ ∈ e7Weights56List := List.mem_toFinset.mp (show -μ ∈ e7Weights56 by rw [← e7_char_self_dual.1]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hμ))
    obtain ⟨c56, hc56⟩ := h56_surj (-μ) hnm
    refine ⟨(true, Sum.inr (Sum.inl c56)), (e8Coset_smul_omega7 _).trans ?_⟩
    simp only [e8CosetTarget, hc56, hneg_fromE7Q (-μ) 1 (by rw [(e7Weights56_props (-μ) (List.mem_toFinset.mpr hnm)).2]; decide), neg_neg]
  · exact ⟨(true, Sum.inl ()), e8Coset_smul_omega7 (true, Sum.inl ())⟩

/-- **Orbit–Stabilizer Bijection `E8CosetIdx × E7Weyl ≃ E8Weyl`** and **`|W(E₈)| = 696729600`**. -/
def e8WeylEquiv : E8CosetIdx × E7Weyl ≃ E8Weyl :=
  Equiv.ofBijective (fun p => e8Coset p.1 * e8Stab p.2) ⟨by
    rintro ⟨a, A₁⟩ ⟨b, A₂⟩ h
    have hab : a = b := e8Coset_orbit_inj <| by simpa [mul_smul, e8Stab_fix_omega7] using congrArg (· • e8Omega7) h
    subst hab; exact Prod.ext rfl (e8Stab_injective (mul_left_cancel h)),
    fun M => by
      obtain ⟨idx, hidx⟩ := e8Coset_orbit_surj (e8Weyl_mem_roots M ((e8_mem_roots_of_norm2 e8Omega7).mp (by decide)))
      obtain ⟨A, hN⟩ := e8Weyl_eq_stab_of_fix_omega7 (N := (e8Coset idx)⁻¹ * M) (by rw [mul_smul, ← hidx, inv_smul_smul])
      exact ⟨(idx, A), by dsimp only; rw [← hN, mul_inv_cancel_left]⟩⟩

instance : Fintype E8Weyl := Fintype.ofEquiv _ e8WeylEquiv
theorem card_e8Weyl : Fintype.card E8Weyl = 696729600 := by
  rw [Fintype.card_congr e8WeylEquiv.symm, Fintype.card_prod, card_e7Weyl]
  simp only [E8CosetIdx, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]

end
end EverythingIsALie.CompactLie.E8
