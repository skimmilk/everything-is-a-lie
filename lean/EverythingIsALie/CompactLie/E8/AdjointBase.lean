/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.ChevalleyAlgebra
import EverythingIsALie.CompactLie.Classical.SpAndSOCharacters
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Concrete 248D Compact Real Lie Algebra `e₈^{comp}`, Compact Group `E₈ = Aut(e₈^{comp}) ⊂ O(248)`, and Haar Measure

Builds on `CompactE8ChevalleyAlgebra` to construct the concrete compact real form `e₈^{comp} ≅ ℝ²⁴⁸`
and compact exceptional Lie group `CompactE8`:
1. Exact positive-root partition `E8PosRoot` (`120 = 56 (D₈) + 64 (Spin⁺)` via `e8PosSplitEquiv`)
   and index equivalence `e8IdxEquiv248 : Fin 8 ⊕ (E8PosRoot ⊕ E8PosRoot) ≃ Fin 248`.
2. Compact real form `e8FromReal : ℝ²⁴⁸ ↪ E8C` onto the `e8Conj`-fixed subspace, real Lie bracket
   `e8Bracket` (bilinear, alternating, Jacobi identity, Euclidean ad-skew-symmetry
   `⟨[x, y], z⟩ = -⟨y, [x, z]⟩`, centerlessness, and explicit Cartan–root brackets).
3. `CompactE8 : Subgroup (Matrix.orthogonalGroup (Fin 248) ℝ)` as `Aut(e₈^{comp})`, closedness,
   `CompactSpace`, `T2Space`, `SecondCountableTopology`, `IsTopologicalGroup`, and its unique
   canonical bi-invariant Mathlib Haar probability measure `e8HaarMeasure`.
-/

namespace EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie
open EverythingIsALie.Lie.E8AdjointRepBridge EverythingIsALie.Lie.SOEvenSpinorRepBridge
noncomputable section

abbrev Vec248R := Fin 248 → ℝ
abbrev Mat248R := Matrix (Fin 248) (Fin 248) ℝ

/-! ### 1. Positive `E₈` Roots (`120 = 56 + 64`) and `248`-Basis Equivalence -/

def isPosE8Root (α : E8Root) : Prop := ∀ k : Fin 8, 0 ≤ e8CoordsZ α.1 k
instance : DecidablePred isPosE8Root := fun α => inferInstanceAs (Decidable (∀ k : Fin 8, 0 ≤ e8CoordsZ α.1 k))
abbrev E8PosRoot := {α : E8Root // isPosE8Root α}

lemma isPosE8Root_not_neg {α : E8Root} (h : isPosE8Root α) : ¬isPosE8Root (negE8Root α) := fun hn => by
  apply e8CoordsZ_ne_zero α.2.1; funext k
  have h1 := h k; have h2 := hn k; rw [negE8Root_val, e8CoordsZ_neg α.2.1, Pi.neg_apply] at h2; simp only [Pi.zero_apply]; omega

lemma isPosE8Root_or_neg (α : E8Root) : isPosE8Root α ∨ isPosE8Root (negE8Root α) := by
  rcases e8CoordsZ_nonneg_or_nonpos α.2.1 with hp | hn
  · exact Or.inl hp
  · refine Or.inr fun k => ?_; rw [negE8Root_val, e8CoordsZ_neg α.2.1, Pi.neg_apply]; have := hn k; omega

lemma isPosE8Root_neg_of_not {α : E8Root} (h : ¬isPosE8Root α) : isPosE8Root (negE8Root α) :=
  (isPosE8Root_or_neg α).resolve_left h

private lemma d8Vec_isPos_iff (x : D8Param) :
    isPosE8Root ⟨d8Vec x, (d8Vec_isE8Vec x).1, trivial⟩ ↔ x.2.2 = true := by
  have h28 : ∀ (p q : Fin 8), p < q → ∀ (b₁ b₂ : Bool) (k : Fin 8),
      let w : Fin 8 → ℤ := fun j => (if j = p then if b₁ then 2 else -2 else 0) + (if j = q then if b₂ then 2 else -2 else 0)
      if b₂ then 0 ≤ e8CoordsZ w k else e8CoordsZ w k ≤ 0 := by decide
  rcases x with ⟨⟨⟨p, q⟩, hpq⟩, b₁, b₂⟩; cases b₂
  · simp only [Bool.false_eq_true, iff_false]; intro hpos
    apply e8CoordsZ_ne_zero (d8Vec_isE8Vec (⟨(p, q), hpq⟩, b₁, false)).1; funext k
    have h1 : 0 ≤ e8CoordsZ (d8Vec (⟨(p, q), hpq⟩, b₁, false)) k := hpos k
    have h2 : e8CoordsZ (d8Vec (⟨(p, q), hpq⟩, b₁, false)) k ≤ 0 := h28 p q hpq b₁ false k
    simp only [Pi.zero_apply]; omega
  · simp only [iff_true]; intro k; exact h28 p q hpq b₁ true k

private lemma spinorVec_isPos_iff (s : PosChiralState 8) :
    isPosE8Root ⟨spinorVec s.1, ((spinorVec_isE8Vec_iff s.1).mpr s.2).1, trivial⟩ ↔ s.1 7 = true := by
  cases h7 : s.1 7
  · simp only [Bool.false_eq_true, iff_false]; intro hpos; have h0 := hpos 0; simp [e8CoordsZ, spinorVec, h7] at h0
  · simp only [iff_true]; intro k
    have hsum4 : 4 ∣ spinorVec s.1 0 + spinorVec s.1 1 + spinorVec s.1 2 + spinorVec s.1 3 +
        spinorVec s.1 4 + spinorVec s.1 5 + spinorVec s.1 6 + spinorVec s.1 7 := by
      simpa [Fin.sum_univ_eight] using ((spinorVec_isE8Vec_iff s.1).mpr s.2).1.2.2
    have hodd (i : Fin 8) : spinorVec s.1 i = -1 ∨ spinorVec s.1 i = 1 := by unfold spinorVec; cases s.1 i <;> simp
    have hv7 : spinorVec s.1 7 = 1 := by simp [spinorVec, h7]
    have h0 := hodd 0; have h1 := hodd 1; have h2 := hodd 2; have h3 := hodd 3
    have h4 := hodd 4; have h5 := hodd 5; have h6 := hodd 6
    fin_cases k <;> simp only [e8CoordsZ, hv7] <;> omega

private lemma hammingWeight_snoc_true (t : FockState 7) :
    hammingWeight (Fin.snoc t true : FockState 8) = hammingWeight t + 1 := by
  have h1 (n : ℕ) (f : FockState n) : hammingWeight f = ∑ i : Fin n, if f i = true then 1 else 0 := by
    simp [hammingWeight, Finset.sum_boole]
  rw [h1, h1, Fin.sum_univ_castSucc]
  have hlast : (Fin.snoc t true : FockState 8) (Fin.last 7) = true := by simp [Fin.snoc]
  rw [hlast]; simp [Fin.snoc_castSucc]

private def ofPosSplit : (D8Pair × Bool) ⊕ NegChiralState 7 → E8PosRoot
  | Sum.inl (p, b) => ⟨⟨d8Vec (p, b, true), (d8Vec_isE8Vec (p, b, true)).1, trivial⟩, (d8Vec_isPos_iff (p, b, true)).mpr rfl⟩
  | Sum.inr t =>
    have hsEven : Even (hammingWeight (Fin.snoc t.1 true : FockState 8)) := by
      rw [hammingWeight_snoc_true]; obtain ⟨m, hm⟩ := t.2; exact ⟨m + 1, by omega⟩
    ⟨⟨spinorVec (Fin.snoc t.1 true), ((spinorVec_isE8Vec_iff _).mpr hsEven).1, trivial⟩,
      (spinorVec_isPos_iff ⟨Fin.snoc t.1 true, hsEven⟩).mpr (by simp [Fin.snoc])⟩

/-- Explicit splitting of the `120` positive `E₈` roots into `56` positive `D₈` roots + `64` positive spinor roots. -/
def e8PosSplitEquiv : E8PosRoot ≃ (D8Pair × Bool) ⊕ NegChiralState 7 :=
  (Equiv.ofBijective ofPosSplit ⟨by
    rintro (⟨p₁, b₁⟩ | t₁) (⟨p₂, b₂⟩ | t₂) h
    · have hv : d8Vec (p₁, b₁, true) = d8Vec (p₂, b₂, true) := congrArg (fun r : E8PosRoot => r.1.1) h
      have heq := d8Vec_injective hv
      exact congrArg Sum.inl (Prod.ext (congrArg (fun x : D8Param => x.1) heq) (congrArg (fun x : D8Param => x.2.1) heq))
    · exfalso; have hv : d8Vec (p₁, b₁, true) 0 % 2 = spinorVec (Fin.snoc t₂.1 true : FockState 8) 0 % 2 :=
        congrArg (fun r : E8PosRoot => r.1.1 0 % 2) h
      have h1 := (d8Vec_isE8Vec (p₁, b₁, true)).2
      have h2 : spinorVec (Fin.snoc t₂.1 true : FockState 8) 0 % 2 ≠ 0 := by unfold spinorVec; cases (Fin.snoc t₂.1 true : FockState 8) 0 <;> decide
      exact h2 (hv.symm.trans h1)
    · exfalso; have hv : spinorVec (Fin.snoc t₁.1 true : FockState 8) 0 % 2 = d8Vec (p₂, b₂, true) 0 % 2 :=
        congrArg (fun r : E8PosRoot => r.1.1 0 % 2) h
      have h1 := (d8Vec_isE8Vec (p₂, b₂, true)).2
      have h2 : spinorVec (Fin.snoc t₁.1 true : FockState 8) 0 % 2 ≠ 0 := by unfold spinorVec; cases (Fin.snoc t₁.1 true : FockState 8) 0 <;> decide
      exact h2 (hv.trans h1)
    · have hv : spinorVec (Fin.snoc t₁.1 true : FockState 8) = spinorVec (Fin.snoc t₂.1 true : FockState 8) :=
        congrArg (fun r : E8PosRoot => r.1.1) h
      have hsn := spinorVec_injective hv
      exact congrArg Sum.inr (Subtype.ext (funext fun i => by simpa [Fin.snoc_castSucc] using congrFun hsn i.castSucc)),
   fun r => by
    cases h : e8IdxEquiv r.1 with
    | inl x =>
      have hx : r.1 = ⟨d8Vec x, (d8Vec_isE8Vec x).1, trivial⟩ := by
        have := congrArg e8IdxEquiv.symm h; rw [Equiv.symm_apply_apply] at this; exact this
      have hb2 : x.2.2 = true := (d8Vec_isPos_iff x).mp (hx ▸ r.2)
      refine ⟨Sum.inl (x.1, x.2.1), Subtype.ext ?_⟩
      rw [hx]; rcases x with ⟨p, b₁, b₂⟩; dsimp only at hb2 ⊢; subst hb2; rfl
    | inr s =>
      have hs : r.1 = ⟨spinorVec s.1, ((spinorVec_isE8Vec_iff s.1).mpr s.2).1, trivial⟩ := by
        have := congrArg e8IdxEquiv.symm h; rw [Equiv.symm_apply_apply] at this; exact this
      have h7 : s.1 7 = true := (spinorVec_isPos_iff s).mp (hs ▸ r.2)
      have hsnoc : s.1 = Fin.snoc (fun i : Fin 7 => s.1 i.castSucc) true := funext fun i =>
        Fin.lastCases (by change s.1 7 = (Fin.snoc _ true : FockState 8) (Fin.last 7); simp [Fin.snoc, h7])
          (fun j => by simp [Fin.snoc_castSucc]) i
      have hodd : Odd (hammingWeight (fun i : Fin 7 => s.1 i.castSucc)) := by
        have hhw : hammingWeight s.1 = hammingWeight (fun i : Fin 7 => s.1 i.castSucc) + 1 := by
          conv_lhs => rw [hsnoc]; exact hammingWeight_snoc_true _
        obtain ⟨m, hm⟩ := s.2; exact ⟨m - 1, by omega⟩
      refine ⟨Sum.inr ⟨fun i : Fin 7 => s.1 i.castSucc, hodd⟩, Subtype.ext ?_⟩
      rw [hs]; apply Subtype.ext; change spinorVec (Fin.snoc (fun i : Fin 7 => s.1 i.castSucc) true) = spinorVec s.1
      exact congrArg spinorVec hsnoc.symm⟩).symm

theorem card_e8PosRoot : Fintype.card E8PosRoot = 120 := by
  have h64 : Fintype.card (NegChiralState 7) = 64 := by
    rw [Fintype.card_subtype]; simpa [chiralStates] using chiralStates_card (by decide : 1 ≤ 7) false
  rw [Fintype.card_congr e8PosSplitEquiv, Fintype.card_sum, Fintype.card_prod,
    (by decide : Fintype.card D8Pair = 28), Fintype.card_bool, h64]

def e8PosRootEquiv120 : E8PosRoot ≃ Fin 120 := Fintype.equivFinOfCardEq card_e8PosRoot

def e8RootEquivBoolPos : E8Root ≃ Bool × E8PosRoot where
  toFun α := if h : isPosE8Root α then (true, ⟨α, h⟩) else (false, ⟨negE8Root α, isPosE8Root_neg_of_not h⟩)
  invFun p := if p.1 then p.2.1 else negE8Root p.2.1
  left_inv α := by dsimp only; by_cases h : isPosE8Root α <;> simp [h]
  right_inv p := by
    rcases p with ⟨b, ⟨α, hα⟩⟩; cases b
    · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, dif_neg (isPosE8Root_not_neg hα), negE8Root_negE8Root]
    · dsimp only; simp only [↓reduceIte, dif_pos hα]

/-- Explicit index equivalence `(Fin 8 ⊕ E8PosRoot ⊕ E8PosRoot) ≃ Fin 248` (`8 + 120 + 120 = 248`). -/
def e8IdxEquiv248 : Fin 8 ⊕ (E8PosRoot ⊕ E8PosRoot) ≃ Fin 248 where
  toFun
    | Sum.inl k => ⟨k.1, by omega⟩
    | Sum.inr (Sum.inl r) => ⟨8 + (e8PosRootEquiv120 r).1, by omega⟩
    | Sum.inr (Sum.inr r) => ⟨128 + (e8PosRootEquiv120 r).1, by omega⟩
  invFun idx :=
    if h0 : idx.1 < 8 then Sum.inl ⟨idx.1, h0⟩
    else if h1 : idx.1 < 128 then Sum.inr (Sum.inl (e8PosRootEquiv120.symm ⟨idx.1 - 8, by omega⟩))
    else Sum.inr (Sum.inr (e8PosRootEquiv120.symm ⟨idx.1 - 128, by omega⟩))
  left_inv x := by
    rcases x with k | r | r
    · simp [k.2]
    · have h1 : ¬(8 + (e8PosRootEquiv120 r).1 < 8) := by omega
      have h2 : 8 + (e8PosRootEquiv120 r).1 < 128 := by omega
      simp [h1, h2]
    · have h1 : ¬(128 + (e8PosRootEquiv120 r).1 < 8) := by omega
      have h2 : ¬(128 + (e8PosRootEquiv120 r).1 < 128) := by omega
      simp [h1, h2]
  right_inv idx := by dsimp only; split_ifs <;> (ext; simp only [Equiv.apply_symm_apply]; try omega)

def e8CartanPart (x : Vec248R) : Fin 8 → ℝ := fun k => x (e8IdxEquiv248 (Sum.inl k))
def e8UPart (x : Vec248R) : E8PosRoot → ℝ := fun r => x (e8IdxEquiv248 (Sum.inr (Sum.inl r)))
def e8VPart (x : Vec248R) : E8PosRoot → ℝ := fun r => x (e8IdxEquiv248 (Sum.inr (Sum.inr r)))
def e8MkVec (c : Fin 8 → ℝ) (u v : E8PosRoot → ℝ) : Vec248R := fun idx =>
  match e8IdxEquiv248.symm idx with
  | Sum.inl k => c k | Sum.inr (Sum.inl r) => u r | Sum.inr (Sum.inr r) => v r

@[simp] lemma e8CartanPart_mk (c : Fin 8 → ℝ) (u v : E8PosRoot → ℝ) : e8CartanPart (e8MkVec c u v) = c := funext fun _ => by simp [e8CartanPart, e8MkVec]
@[simp] lemma e8UPart_mk (c : Fin 8 → ℝ) (u v : E8PosRoot → ℝ) : e8UPart (e8MkVec c u v) = u := funext fun _ => by simp [e8UPart, e8MkVec]
@[simp] lemma e8VPart_mk (c : Fin 8 → ℝ) (u v : E8PosRoot → ℝ) : e8VPart (e8MkVec c u v) = v := funext fun _ => by simp [e8VPart, e8MkVec]
@[simp] lemma e8MkVec_eta (x : Vec248R) : e8MkVec (e8CartanPart x) (e8UPart x) (e8VPart x) = x := by
  funext idx; simp only [e8MkVec, e8CartanPart, e8UPart, e8VPart]
  have e := congrArg x (e8IdxEquiv248.apply_symm_apply idx)
  cases h : e8IdxEquiv248.symm idx with
  | inl _ => rw [h] at e; exact e
  | inr r => cases r with | inl _ => rw [h] at e; exact e | inr _ => rw [h] at e; exact e

lemma e8Vec_ext {x y : Vec248R} (hc : e8CartanPart x = e8CartanPart y)
    (hu : e8UPart x = e8UPart y) (hv : e8VPart x = e8VPart y) : x = y := by
  rw [← e8MkVec_eta x, ← e8MkVec_eta y, hc, hu, hv]

lemma dotProduct_eq_e8Parts (x y : Vec248R) :
    dotProduct x y = dotProduct (e8CartanPart x) (e8CartanPart y) +
      (∑ r : E8PosRoot, e8UPart x r * e8UPart y r) + ∑ r : E8PosRoot, e8VPart x r * e8VPart y r := by
  unfold dotProduct; rw [← Equiv.sum_comp e8IdxEquiv248]
  simp only [Fintype.sum_sum_type, e8CartanPart, e8UPart, e8VPart]; ring

/-! ### 2. Compact Real Form `e₈^{comp} ≅ ℝ²⁴⁸`, Lie Bracket, Jacobi, Ad-Skew-Symmetry & Centerlessness -/

def e8FromReal (x : Vec248R) : E8C :=
  (fun k => (e8CartanPart x k : ℂ) * Complex.I,
   fun α => if h : isPosE8Root α then ((e8UPart x ⟨α, h⟩ : ℂ) + (e8VPart x ⟨α, h⟩ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)
    else ((e8UPart x ⟨negE8Root α, isPosE8Root_neg_of_not h⟩ : ℂ) -
          (e8VPart x ⟨negE8Root α, isPosE8Root_neg_of_not h⟩ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ))

def e8ToReal (Z : E8C) : Vec248R :=
  e8MkVec (fun k => (Z.1 k).im) (fun r => Real.sqrt 2 * (Z.2 r.1).re) (fun r => Real.sqrt 2 * (Z.2 r.1).im)

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity

@[simp] lemma e8ToReal_e8FromReal (x : Vec248R) : e8ToReal (e8FromReal x) = x := by
  apply e8Vec_ext <;> funext i
  · simp [e8ToReal, e8FromReal]
  · simp only [e8ToReal, e8UPart_mk, e8FromReal, dif_pos i.2, Complex.div_ofReal_re,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
    field_simp [sqrt2_ne_zero]; ring
  · simp only [e8ToReal, e8VPart_mk, e8FromReal, dif_pos i.2, Complex.div_ofReal_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    field_simp [sqrt2_ne_zero]

lemma e8FromReal_injective : Function.Injective e8FromReal := Function.LeftInverse.injective e8ToReal_e8FromReal

lemma e8Conj_e8FromReal (x : Vec248R) : e8Conj (e8FromReal x) = e8FromReal x := by
  ext i
  · simp [e8Conj, e8FromReal]
  · simp only [e8Conj, e8FromReal]
    by_cases h : isPosE8Root i
    · rw [dif_pos h, dif_neg (isPosE8Root_not_neg h)]; simp [sub_eq_add_neg]
    · rw [dif_neg h, dif_pos (isPosE8Root_neg_of_not h)]; simp [sub_eq_add_neg]

lemma e8FromReal_e8ToReal_of_conj {Z : E8C} (hZ : e8Conj Z = Z) : e8FromReal (e8ToReal Z) = Z := by
  ext i
  · have hi := congrFun (congrArg Prod.fst hZ) i
    have hre : (Z.1 i).re = 0 := by have := congrArg Complex.re hi; simp [e8Conj] at this; linarith
    apply Complex.ext <;> simp [e8FromReal, e8ToReal, hre]
  · by_cases h : isPosE8Root i
    · simp only [e8FromReal, e8ToReal, e8UPart_mk, e8VPart_mk, dif_pos h]
      apply Complex.ext
      · simp [Complex.div_ofReal_re, mul_div_cancel_left₀ _ sqrt2_ne_zero]
      · simp [Complex.div_ofReal_im, mul_div_cancel_left₀ _ sqrt2_ne_zero]
    · have hn := congrFun (congrArg Prod.snd hZ) i
      simp only [e8FromReal, e8ToReal, e8UPart_mk, e8VPart_mk, dif_neg h]
      rw [← hn]; simp only [e8Conj]
      apply Complex.ext
      · simp [Complex.div_ofReal_re, mul_div_cancel_left₀ _ sqrt2_ne_zero]
      · simp [Complex.div_ofReal_im]; field_simp [sqrt2_ne_zero]

lemma e8FromReal_add (x y : Vec248R) : e8FromReal (x + y) = e8FromReal x + e8FromReal y := by
  ext i; · simp [e8FromReal, e8CartanPart]; ring
  · simp only [e8FromReal, e8UPart, e8VPart, Prod.snd_add, Pi.add_apply]; split_ifs <;> (push_cast; ring)

lemma e8FromReal_smul (c : ℝ) (x : Vec248R) : e8FromReal (c • x) = (c : ℂ) • e8FromReal x := by
  ext i; · simp [e8FromReal, e8CartanPart]; ring
  · simp only [e8FromReal, e8UPart, e8VPart, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> (push_cast; ring)

lemma e8FromReal_neg (x : Vec248R) : e8FromReal (-x) = -e8FromReal x := by simpa using e8FromReal_smul (-1) x
lemma e8FromReal_zero : e8FromReal 0 = 0 := by simpa using e8FromReal_smul 0 0

lemma e8CForm_e8FromReal (x y : Vec248R) : e8CForm (e8FromReal x) (e8FromReal y) = -((dotProduct x y : ℝ) : ℂ) := by
  rw [e8CForm, dotProduct_eq_e8Parts]
  have hH : (∑ k : Fin 8, (e8FromReal x).1 k * (e8FromReal y).1 k) = -((dotProduct (e8CartanPart x) (e8CartanPart y) : ℝ) : ℂ) := by
    simp only [e8FromReal, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ((e8CartanPart x k : ℂ) * Complex.I) * ((e8CartanPart y k : ℂ) * Complex.I) =
      (e8CartanPart x k : ℂ) * (e8CartanPart y k : ℂ) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring
  have hR : (∑ α : E8Root, (e8FromReal x).2 α * (e8FromReal y).2 (negE8Root α)) =
      ((∑ r : E8PosRoot, e8UPart x r * e8UPart y r : ℝ) : ℂ) + ((∑ r : E8PosRoot, e8VPart x r * e8VPart y r : ℝ) : ℂ) := by
    rw [← Equiv.sum_comp e8RootEquivBoolPos.symm, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast sqrt2_ne_zero
    simp only [e8RootEquivBoolPos, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true, negE8Root_negE8Root, e8FromReal,
      dif_pos r.2, dif_neg (isPosE8Root_not_neg r.2)]
    field_simp [hne]; rw [hsq]
    linear_combination (-(e8VPart x r : ℂ) * (e8VPart y r : ℂ) * 2) * Complex.I_sq
  rw [hH, hR]; push_cast; ring

/-- Concrete real Lie bracket on `e₈^{comp} ≅ ℝ²⁴⁸`. -/
def e8Bracket (x y : Vec248R) : Vec248R := e8ToReal (e8CBracket (e8FromReal x) (e8FromReal y))

lemma e8FromReal_e8Bracket (x y : Vec248R) : e8FromReal (e8Bracket x y) = e8CBracket (e8FromReal x) (e8FromReal y) :=
  e8FromReal_e8ToReal_of_conj (by rw [e8Conj_bracket, e8Conj_e8FromReal, e8Conj_e8FromReal])

theorem e8Bracket_add_left (x₁ x₂ y : Vec248R) : e8Bracket (x₁ + x₂) y = e8Bracket x₁ y + e8Bracket x₂ y :=
  e8FromReal_injective <| by rw [e8FromReal_e8Bracket, e8FromReal_add, e8CBracket_add_left, e8FromReal_add, e8FromReal_e8Bracket, e8FromReal_e8Bracket]
theorem e8Bracket_add_right (x y₁ y₂ : Vec248R) : e8Bracket x (y₁ + y₂) = e8Bracket x y₁ + e8Bracket x y₂ :=
  e8FromReal_injective <| by rw [e8FromReal_e8Bracket, e8FromReal_add, e8CBracket_add_right, e8FromReal_add, e8FromReal_e8Bracket, e8FromReal_e8Bracket]
theorem e8Bracket_smul_left (c : ℝ) (x y : Vec248R) : e8Bracket (c • x) y = c • e8Bracket x y :=
  e8FromReal_injective <| by rw [e8FromReal_e8Bracket, e8FromReal_smul, e8CBracket_smul_left, e8FromReal_smul, e8FromReal_e8Bracket]
theorem e8Bracket_smul_right (c : ℝ) (x y : Vec248R) : e8Bracket x (c • y) = c • e8Bracket x y :=
  e8FromReal_injective <| by rw [e8FromReal_e8Bracket, e8FromReal_smul, e8CBracket_smul_right, e8FromReal_smul, e8FromReal_e8Bracket]
@[simp] theorem e8Bracket_zero_left (y : Vec248R) : e8Bracket 0 y = 0 := by simpa using e8Bracket_smul_left 0 0 y
@[simp] theorem e8Bracket_zero_right (x : Vec248R) : e8Bracket x 0 = 0 := by simpa using e8Bracket_smul_right 0 x 0

theorem e8Bracket_skew (x y : Vec248R) : e8Bracket x y = -e8Bracket y x :=
  e8FromReal_injective <| by rw [e8FromReal_e8Bracket, e8FromReal_neg, e8FromReal_e8Bracket, e8CBracket_skew]
theorem e8Bracket_self (x : Vec248R) : e8Bracket x x = 0 :=
  e8FromReal_injective <| by rw [e8FromReal_e8Bracket, e8CBracket_self, e8FromReal_zero]

/-- Exact Jacobi identity on `e₈^{comp} ≅ ℝ²⁴⁸`. -/
theorem e8Bracket_jacobi (x y z : Vec248R) :
    e8Bracket x (e8Bracket y z) + e8Bracket y (e8Bracket z x) + e8Bracket z (e8Bracket x y) = 0 :=
  e8FromReal_injective <| by simp only [e8FromReal_add, e8FromReal_e8Bracket, e8FromReal_zero]; exact e8CBracket_jacobi _ _ _

/-- **Ad-Skew-Symmetry (Compactness / Negative-Definite Killing Form):** `⟨[x, y], z⟩ = -⟨y, [x, z]⟩`. -/
theorem dotProduct_e8Bracket_skew (x y z : Vec248R) :
    dotProduct (e8Bracket x y) z = -dotProduct y (e8Bracket x z) := by
  have hmain : e8CForm (e8FromReal (e8Bracket x y)) (e8FromReal z) = -e8CForm (e8FromReal y) (e8FromReal (e8Bracket x z)) := by
    rw [e8FromReal_e8Bracket, e8FromReal_e8Bracket, e8CBracket_skew (e8FromReal x) (e8FromReal y),
      show e8CForm (-e8CBracket (e8FromReal y) (e8FromReal x)) (e8FromReal z) =
        -e8CForm (e8CBracket (e8FromReal y) (e8FromReal x)) (e8FromReal z) by simp [e8CForm]; ring, e8CForm_bracket]
  rw [e8CForm_e8FromReal, e8CForm_e8FromReal] at hmain
  apply Complex.ofReal_injective; push_cast; linear_combination -hmain

/-- **Centerlessness of `e₈^{comp}`:** the only element commuting with all of `ℝ²⁴⁸` is `0`. -/
theorem e8Bracket_centerless (w : Vec248R) (hw : ∀ u : Vec248R, e8Bracket w u = 0) : w = 0 := by
  have hwC (u : Vec248R) : e8CBracket (e8FromReal w) (e8FromReal u) = 0 := by rw [← e8FromReal_e8Bracket, hw u, e8FromReal_zero]
  have hroot0 (α : E8Root) : (e8FromReal w).2 α = 0 := by
    have hex : ∃ k : Fin 8, halfVec ℂ α.1 k ≠ 0 := by
      by_contra hall; push Not at hall
      exact e8Vec_ne_zero α.2.1 (funext fun k => Int.cast_injective (α := ℂ) (by simpa [halfVec] using hall k))
    obtain ⟨k, hk⟩ := hex
    have h0 := congrFun (congrArg Prod.snd (hwC (e8MkVec (Pi.single k 1) 0 0))) α
    have hfr : e8FromReal (e8MkVec (Pi.single k 1) 0 0) = Complex.I • e8CH k := by
      ext j; · simp only [e8FromReal, e8CartanPart_mk, e8CH, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> simp
      · simp [e8FromReal, e8CH]
    rw [hfr, e8CBracket_smul_right, e8CBracket_skew, e8CBracket_H_any] at h0
    simp only [Prod.smul_snd, Prod.snd_neg, Pi.smul_apply, Pi.neg_apply, Prod.snd_zero, Pi.zero_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp (mul_eq_zero.mp (neg_eq_zero.mp (by simpa [mul_neg] using h0)) |>.resolve_left Complex.I_ne_zero)).resolve_left hk
  have hcart0 : (e8FromReal w).1 = 0 := by
    have hdot0 (k : Fin 8) : ∑ i : Fin 8, halfVec ℂ (e8SimpleVec k) i * (e8FromReal w).1 i = 0 := by
      let r : E8Root := ⟨e8SimpleVec k, e8SimpleVec_isE8Vec k, trivial⟩
      have hrpos : isPosE8Root r := fun m => by
        have h : e8CoordsZ r.1 = Pi.single k 1 := e8CoordsZ_unique r.2.1 (by
          rw [Finset.sum_eq_single k]; · simp [r]
          · intro j _ hjk; simp [hjk]
          · intro h'; exact (h' (Finset.mem_univ _)).elim)
        rw [h]; simp [Pi.single_apply]; split_ifs <;> omega
      let u : Vec248R := e8MkVec 0 (Pi.single ⟨r, hrpos⟩ 1) 0
      have h0 := congrFun (congrArg Prod.snd (hwC u)) r
      have hfr_r : (e8FromReal u).2 r = 1 / (Real.sqrt 2 : ℂ) := by simp [e8FromReal, u, dif_pos hrpos]
      have hfr1 : (e8FromReal u).1 = 0 := by funext i; simp [e8FromReal, u]
      have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast sqrt2_ne_zero
      simp only [e8CBracket, hroot0, hfr1, hfr_r, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, dite_eq_ite, ite_self, add_zero, Prod.snd_zero, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right (one_div_ne_zero hne2)
    funext i; have hdecomp := e8_linear_decomp_K ℂ (Pi.single i (1 : ℂ))
    have h1 : (e8FromReal w).1 i = ∑ j : Fin 8, (Pi.single i (1 : ℂ) : Fin 8 → ℂ) j * (e8FromReal w).1 j := by simp [Pi.single_apply]
    rw [h1, hdecomp]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show ∑ j : Fin 8, e8CoordsK ℂ (Pi.single i 1) k * halfVec ℂ (e8SimpleVec k) j * (e8FromReal w).1 j =
      e8CoordsK ℂ (Pi.single i 1) k * ∑ j : Fin 8, halfVec ℂ (e8SimpleVec k) j * (e8FromReal w).1 j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hdot0 k, mul_zero]
  exact e8FromReal_injective (by rw [e8FromReal_zero]; exact Prod.ext hcart0 (funext hroot0))

/-- Explicit basis vectors and Cartan–root brackets `[H(c), U_r] = (α_r · c) V_r`, `[H(c), V_r] = -(α_r · c) U_r`, `[U_r, V_r] = H(α_r)`. -/
def e8OfCartan (c : Fin 8 → ℝ) : Vec248R := e8MkVec c 0 0
def e8BasisU (r : E8PosRoot) : Vec248R := e8MkVec 0 (Pi.single r 1) 0
def e8BasisV (r : E8PosRoot) : Vec248R := e8MkVec 0 0 (Pi.single r 1)

private lemma e8CBracket_ofCartan (c : Fin 8 → ℝ) (Y : E8C) :
    e8CBracket (e8FromReal (e8OfCartan c)) Y = (0, fun α => ((dotProduct (halfVec ℝ α.1) c : ℝ) : ℂ) * Complex.I * Y.2 α) := by
  have h0 : (e8FromReal (e8OfCartan c)).2 = 0 := funext fun α => by simp [e8FromReal, e8OfCartan]
  ext i
  · simp [e8CBracket, h0]
  · change (∑ k : Fin 8, halfVec ℂ i.1 k * (e8FromReal (e8OfCartan c)).1 k) * Y.2 i -
        (∑ k : Fin 8, halfVec ℂ i.1 k * Y.1 k) * (e8FromReal (e8OfCartan c)).2 i +
        (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then
          (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * (e8FromReal (e8OfCartan c)).2 α * Y.2 ⟨i.1 - α.1, h, trivial⟩ else 0) = _
    rw [h0]; simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero]
    congr 1; simp only [e8FromReal, e8OfCartan, e8CartanPart_mk, dotProduct, halfVec, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem e8Bracket_cartan_U (c : Fin 8 → ℝ) (r : E8PosRoot) :
    e8Bracket (e8OfCartan c) (e8BasisU r) = (dotProduct (halfVec ℝ r.1.1) c) • e8BasisV r := by
  apply e8FromReal_injective; rw [e8FromReal_e8Bracket, e8CBracket_ofCartan, e8FromReal_smul]
  ext i; · simp [e8FromReal, e8BasisV]
  · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, e8FromReal, e8BasisU, e8BasisV, e8UPart_mk, e8VPart_mk, Pi.zero_apply]
    by_cases h : isPosE8Root i
    · rw [dif_pos h, dif_pos h]; by_cases hir : (⟨i, h⟩ : E8PosRoot) = r
      · rcases hir with rfl; simp; ring
      · simp [hir]
    · rw [dif_neg h, dif_neg h]; by_cases hir : (⟨negE8Root i, isPosE8Root_neg_of_not h⟩ : E8PosRoot) = r
      · have hi : i = negE8Root r.1 := by rw [← hir]; simp
        subst hi; have hnd : dotProduct (halfVec ℝ (negE8Root r.1).1) c = -dotProduct (halfVec ℝ r.1.1) c := by simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib]
        rw [hnd]; simp; ring
      · simp [hir]

theorem e8Bracket_cartan_V (c : Fin 8 → ℝ) (r : E8PosRoot) :
    e8Bracket (e8OfCartan c) (e8BasisV r) = -(dotProduct (halfVec ℝ r.1.1) c) • e8BasisU r := by
  apply e8FromReal_injective; rw [e8FromReal_e8Bracket, e8CBracket_ofCartan, e8FromReal_smul]
  ext i; · simp [e8FromReal, e8BasisU]
  · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, e8FromReal, e8BasisU, e8BasisV, e8UPart_mk, e8VPart_mk, Pi.zero_apply]
    by_cases h : isPosE8Root i
    · rw [dif_pos h, dif_pos h]; by_cases hir : (⟨i, h⟩ : E8PosRoot) = r
      · rcases hir with rfl; simp; linear_combination ((dotProduct (halfVec ℝ i.1) c : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) * Complex.I_sq
      · simp [hir]
    · rw [dif_neg h, dif_neg h]; by_cases hir : (⟨negE8Root i, isPosE8Root_neg_of_not h⟩ : E8PosRoot) = r
      · have hi : i = negE8Root r.1 := by rw [← hir]; simp
        subst hi; have hnd : dotProduct (halfVec ℝ (negE8Root r.1).1) c = -dotProduct (halfVec ℝ r.1.1) c := by simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib]
        rw [hnd]; simp; linear_combination -((dotProduct (halfVec ℝ r.1.1) c : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) * Complex.I_sq
      · simp [hir]

theorem e8Bracket_U_V (r : E8PosRoot) : e8Bracket (e8BasisU r) (e8BasisV r) = e8OfCartan (halfVec ℝ r.1.1) := by
  apply e8FromReal_injective; rw [e8FromReal_e8Bracket]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast sqrt2_ne_zero
  have hU : e8FromReal (e8BasisU r) = (1 / (Real.sqrt 2 : ℂ)) • (e8CE r.1 + e8CE (negE8Root r.1)) := by
    ext i; · simp [e8FromReal, e8BasisU, e8CE]
    · simp only [e8FromReal, e8BasisU, e8UPart_mk, e8VPart_mk, e8CE, Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      by_cases h : isPosE8Root i
      · rw [dif_pos h]; have hne' : i ≠ negE8Root r.1 := fun he => isPosE8Root_not_neg r.2 (he ▸ h)
        by_cases hir : i = r.1; · subst hir; simp [hne']
        · simp [hne', hir, show (⟨i, h⟩ : E8PosRoot) ≠ r from fun he => hir (congrArg Subtype.val he)]
      · rw [dif_neg h]; have hne' : i ≠ r.1 := fun he => h (he ▸ r.2)
        by_cases hir : i = negE8Root r.1; · subst hir; simp [hne']
        · simp [hne', hir, show (⟨negE8Root i, isPosE8Root_neg_of_not h⟩ : E8PosRoot) ≠ r from fun he => hir (by have := congrArg (negE8Root ∘ Subtype.val) he; simpa using this)]
  have hV : e8FromReal (e8BasisV r) = (Complex.I / (Real.sqrt 2 : ℂ)) • (e8CE r.1 - e8CE (negE8Root r.1)) := by
    ext i; · simp [e8FromReal, e8BasisV, e8CE]
    · simp only [e8FromReal, e8BasisV, e8UPart_mk, e8VPart_mk, e8CE, Prod.smul_snd, Prod.snd_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases h : isPosE8Root i
      · rw [dif_pos h]; have hne' : i ≠ negE8Root r.1 := fun he => isPosE8Root_not_neg r.2 (he ▸ h)
        by_cases hir : i = r.1; · subst hir; simp [hne']
        · simp [hne', hir, show (⟨i, h⟩ : E8PosRoot) ≠ r from fun he => hir (congrArg Subtype.val he)]
      · rw [dif_neg h]; have hne' : i ≠ r.1 := fun he => h (he ▸ r.2)
        by_cases hir : i = negE8Root r.1; · subst hir; simp [hne']; ring
        · simp [hne', hir, show (⟨negE8Root i, isPosE8Root_neg_of_not h⟩ : E8PosRoot) ≠ r from fun he => hir (by have := congrArg (negE8Root ∘ Subtype.val) he; simpa using this)]
  have hnegR (X Y : E8C) : e8CBracket X (-Y) = -e8CBracket X Y := by simpa using e8CBracket_smul_right (-1) X Y
  rw [hU, hV, e8CBracket_smul_left, e8CBracket_smul_right, smul_smul, sub_eq_add_neg, e8CBracket_add_left, e8CBracket_add_right, e8CBracket_add_right,
    hnegR, hnegR, e8CBracket_self, e8CBracket_self, e8CBracket_skew (e8CE (negE8Root r.1)) (e8CE r.1), e8CBracket_EE_neg]
  ext i
  · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_neg, Prod.fst_zero, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul, e8FromReal, e8OfCartan, e8CartanPart_mk, halfVec]
    push_cast; field_simp [hne]; rw [hsq]; ring
  · simp [e8FromReal, e8OfCartan]

/-! ### 3. Concrete Compact Exceptional Lie Group `CompactE8 = Aut(e₈^{comp}) ⊂ O(248)` & Haar Measure -/

lemma orth_mul_t {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) : g.1 * g.1ᵀ = 1 := by have h := g.2; rwa [Matrix.mem_orthogonalGroup_iff] at h
lemma orth_t_mul {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) : g.1ᵀ * g.1 = 1 := by have h := g.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
lemma orth_inv_val {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) : (g⁻¹).1 = g.1ᵀ := by
  change star g.1 = g.1ᵀ; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
lemma orth_dot {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) (X Y : Fin n → ℝ) : dotProduct (g.1 *ᵥ X) (g.1 *ᵥ Y) = dotProduct X Y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, orth_t_mul g, Matrix.one_mulVec]

/-- Concrete compact exceptional Lie group `CompactE8 = Aut(e₈^{comp}) ⊂ O(248)`. -/
def CompactE8 : Subgroup (Matrix.orthogonalGroup (Fin 248) ℝ) where
  carrier := { g | ∀ x y : Vec248R, e8Bracket (g.1 *ᵥ x) (g.1 *ᵥ y) = g.1 *ᵥ e8Bracket x y }
  one_mem' _ _ := by simp
  mul_mem' {g h} hg hh x y := by
    change e8Bracket ((g.1 * h.1) *ᵥ x) ((g.1 * h.1) *ᵥ y) = (g.1 * h.1) *ᵥ e8Bracket x y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hh]
  inv_mem' {g} hg x y := by
    rw [orth_inv_val]
    have h1 : g.1 *ᵥ (g.1ᵀ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, orth_mul_t g, Matrix.one_mulVec]
    have h2 : g.1 *ᵥ (g.1ᵀ *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, orth_mul_t g, Matrix.one_mulVec]
    calc e8Bracket (g.1ᵀ *ᵥ x) (g.1ᵀ *ᵥ y)
        = g.1ᵀ *ᵥ (g.1 *ᵥ e8Bracket (g.1ᵀ *ᵥ x) (g.1ᵀ *ᵥ y)) := by rw [Matrix.mulVec_mulVec, orth_t_mul g, Matrix.one_mulVec]
      _ = g.1ᵀ *ᵥ e8Bracket (g.1 *ᵥ (g.1ᵀ *ᵥ x)) (g.1 *ᵥ (g.1ᵀ *ᵥ y)) := by rw [← hg]
      _ = g.1ᵀ *ᵥ e8Bracket x y := by rw [h1, h2]

lemma mem_compactE8_iff (g : Matrix.orthogonalGroup (Fin 248) ℝ) :
    g ∈ CompactE8 ↔ ∀ x y : Vec248R, e8Bracket (g.1 *ᵥ x) (g.1 *ᵥ y) = g.1 *ᵥ e8Bracket x y := Iff.rfl

private lemma continuous_mulVec_orth248 (v : Vec248R) : Continuous (fun g : Matrix.orthogonalGroup (Fin 248) ℝ => g.1 *ᵥ v) := by
  refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous fun g : Matrix.orthogonalGroup (Fin 248) ℝ => (g.1 : Mat248R)))) continuous_const

lemma continuous_e8Bracket : Continuous (fun p : Vec248R × Vec248R => e8Bracket p.1 p.2) := by
  have hlin (x y : Vec248R) : e8Bracket x y = ∑ i : Fin 248, ∑ j : Fin 248, (x i * y j) • e8Bracket (Pi.single i 1) (Pi.single j 1) := by
    have hx : x = ∑ i : Fin 248, x i • Pi.single i (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
    have hy : y = ∑ j : Fin 248, y j • Pi.single j (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
    have hsumL : ∀ (s : Finset (Fin 248)) (f : Fin 248 → Vec248R) (z : Vec248R), e8Bracket (∑ i ∈ s, f i) z = ∑ i ∈ s, e8Bracket (f i) z := fun s f z => by
      induction s using Finset.induction_on with | empty => simp | insert a t ha ih => rw [Finset.sum_insert ha, e8Bracket_add_left, ih, Finset.sum_insert ha]
    have hsumR : ∀ (s : Finset (Fin 248)) (z : Vec248R) (f : Fin 248 → Vec248R), e8Bracket z (∑ j ∈ s, f j) = ∑ j ∈ s, e8Bracket z (f j) := fun s z f => by
      induction s using Finset.induction_on with | empty => simp | insert a t ha ih => rw [Finset.sum_insert ha, e8Bracket_add_right, ih, Finset.sum_insert ha]
    conv_lhs => rw [hx, hsumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e8Bracket_smul_left]; conv_lhs => rw [hy, hsumR]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [e8Bracket_smul_right, smul_smul]
  rw [show (fun p : Vec248R × Vec248R => e8Bracket p.1 p.2) = fun p => ∑ i : Fin 248, ∑ j : Fin 248, (p.1 i * p.2 j) • e8Bracket (Pi.single i 1) (Pi.single j 1) from funext fun p => hlin p.1 p.2]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)).smul continuous_const

/-- `CompactE8` is closed in `O(248)`, hence compact Hausdorff second-countable and a topological group. -/
theorem isClosed_compactE8 : IsClosed (CompactE8 : Set (Matrix.orthogonalGroup (Fin 248) ℝ)) := by
  have hEq : (CompactE8 : Set (Matrix.orthogonalGroup (Fin 248) ℝ)) =
      ⋂ (x : Vec248R) (y : Vec248R) (k : Fin 248), { g | e8Bracket (g.1 *ᵥ x) (g.1 *ᵥ y) k = (g.1 *ᵥ e8Bracket x y) k } := by
    ext g; simp [mem_compactE8_iff, funext_iff]
  rw [hEq]; exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun k =>
    isClosed_eq ((continuous_apply k).comp (continuous_e8Bracket.comp ((continuous_mulVec_orth248 x).prodMk (continuous_mulVec_orth248 y))))
      ((continuous_apply k).comp (continuous_mulVec_orth248 (e8Bracket x y)))

instance instCompactSpaceCompactE8 : CompactSpace CompactE8 := isCompact_iff_compactSpace.mp isClosed_compactE8.isCompact
instance instT2SpaceCompactE8 : T2Space CompactE8 := inferInstance
instance instSecondCountableCompactE8 : SecondCountableTopology CompactE8 := by
  have : SecondCountableTopology (Matrix (Fin 248) (Fin 248) ℝ) := (inferInstance : SecondCountableTopology (Fin 248 → Fin 248 → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 248) ℝ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instIsTopologicalGroupOrthogonalGroup248 : IsTopologicalGroup (Matrix.orthogonalGroup (Fin 248) ℝ) where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _
instance instIsTopologicalGroupCompactE8 : IsTopologicalGroup CompactE8 := inferInstance
instance instMeasurableSpaceCompactE8 : MeasurableSpace CompactE8 := borel CompactE8
instance instBorelSpaceCompactE8 : BorelSpace CompactE8 := ⟨rfl⟩
private def e8UnivPositiveCompact : PositiveCompacts CompactE8 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The unique canonical normalized bi-invariant Haar probability measure on `CompactE8`. -/
def e8HaarMeasure : Measure CompactE8 := Measure.haarMeasure e8UnivPositiveCompact
instance e8HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure e8HaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance e8HaarMeasure_isProbability : IsProbabilityMeasure e8HaarMeasure := ⟨Measure.haarMeasure_self⟩
theorem e8HaarMeasure_unique (μ : Measure CompactE8) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = e8HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ e8HaarMeasure
instance e8HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant e8HaarMeasure := by
  refine ⟨fun g => ?_⟩; let μ' : Measure CompactE8 := Measure.map (· * g) e8HaarMeasure
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) e8HaarMeasure) = Measure.map (· * g) e8HaarMeasure
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable,
      show (fun x : CompactE8 => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact e8HaarMeasure_unique μ'

end
end EverythingIsALie.CompactLie.E8Group
