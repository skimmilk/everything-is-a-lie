/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.SMEFTFlavorTensors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Flavor-Symmetry Tensor Spaces for `ΔB = 1` Dimension-6 SMEFT Operators

Constructs the concrete real vector spaces of `N_f`-generation Wilson coefficient tensors
for the two symmetry-constrained baryon-number-violating (`ΔB = 1`) Warsaw operators
(`Q_qqu` and `Q_qqq`, alongside general complex `Q_duq` and `Q_duu` from
`SMEFTFlavorTensors.lean`), and proves their exact real dimensions (`Module.finrank ℝ`):

1. `ComplexSym12Ten4 N_f` (`Q_qqu`): symmetric in the first two quark indices
   `T_{rpst} = T_{prst}`, with `N_f³(N_f + 1)/2` CP-even, `N_f³(N_f + 1)/2` CP-odd,
   and `N_f³(N_f + 1)` total real parameters.
2. `ComplexQqqTen4 N_f` (`Q_qqq`): obeys the Abbott–Wise / AJMT cyclic identity
   `T_{prst} + T_{rpst} = T_{srpt} + T_{rspt}`, proved via explicit surjective constraint
   map + rank-nullity to have `N_f²(2 N_f² + 1)/3` CP-even, `N_f²(2 N_f² + 1)/3` CP-odd,
   and `2 N_f²(2 N_f² + 1)/3` total real parameters.
-/

namespace EverythingIsALie.Parameters
noncomputable section

/-- First-pair-symmetric real 4-index space (`Q_qqu` CP-even / CP-odd part): `T_{rpst} = T_{prst}`. -/
def RealSym12Ten4 (N_f : ℕ) :
    Submodule ℝ (Fin N_f → Fin N_f → Fin N_f → Fin N_f → ℝ) where
  carrier := {T | ∀ p r s t, T r p s t = T p r s t}
  add_mem' h1 h2 p r s t := by simp [h1 p r s t, h2 p r s t]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c _ h p r s t := by simp [h p r s t]

/-- First-pair-symmetric complex 4-index space (`Q_qqu`): `T_{rpst} = T_{prst}`. -/
def ComplexSym12Ten4 (N_f : ℕ) :
    Submodule ℝ (Fin N_f → Fin N_f → Fin N_f → Fin N_f → ℂ) where
  carrier := {T | ∀ p r s t, T r p s t = T p r s t}
  add_mem' h1 h2 p r s t := by simp [h1 p r s t, h2 p r s t]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c _ h p r s t := by simp [h p r s t]

theorem finrank_complexSym12Ten4 (N_f : ℕ) :
    Module.finrank ℝ (RealSym12Ten4 N_f) = N_f ^ 3 * (N_f + 1) / 2 ∧
      Module.finrank ℝ (ComplexSym12Ten4 N_f) = N_f ^ 3 * (N_f + 1) := by
  let eR : RealSym12Ten4 N_f ≃ₗ[ℝ] (SymPair N_f × Fin N_f × Fin N_f → ℝ) :=
    { toFun := fun T x => T.1 x.1.1.1 x.1.1.2 x.2.1 x.2.2
      invFun := fun f => ⟨fun p r s t => f (mkSymPair p r, s, t),
        fun p r s t => by dsimp only; rw [mkSymPair_comm r p]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun T => Subtype.ext <| funext fun p => funext fun r => funext fun s =>
        funext fun t => by dsimp only [mkSymPair]; split_ifs; rfl; exact T.2 p r s t
      right_inv := fun f => funext fun ⟨x, s, t⟩ => by simp [mkSymPair_self_le] }
  let eC : ComplexSym12Ten4 N_f ≃ₗ[ℝ] RealSym12Ten4 N_f × RealSym12Ten4 N_f :=
    { toFun := fun T =>
        (⟨fun p r s t => (T.1 p r s t).re, fun p r s t => congrArg Complex.re (T.2 p r s t)⟩,
         ⟨fun p r s t => (T.1 p r s t).im, fun p r s t => congrArg Complex.im (T.2 p r s t)⟩)
      invFun := fun P =>
        ⟨fun p r s t => (P.1.1 p r s t : ℂ) + (P.2.1 p r s t : ℂ) * Complex.I,
         fun p r s t => by simp [P.1.2 p r s t, P.2.2 p r s t]⟩
      map_add' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun c T => Prod.ext
        (Subtype.ext <| funext fun p => funext fun r => funext fun s => funext fun t => by
          simp [Complex.real_smul])
        (Subtype.ext <| funext fun p => funext fun r => funext fun s => funext fun t => by
          simp [Complex.real_smul])
      left_inv := fun T => Subtype.ext <| funext fun p => funext fun r => funext fun s =>
        funext fun t => Complex.re_add_im (T.1 p r s t)
      right_inv := fun P => Prod.ext
        (Subtype.ext <| funext fun _ => funext fun _ => funext fun _ => funext fun _ => by simp)
        (Subtype.ext <| funext fun _ => funext fun _ => funext fun _ => funext fun _ => by simp) }
  have hR : Module.finrank ℝ (RealSym12Ten4 N_f) = Fintype.card (SymPair N_f) * (N_f * N_f) := by
    rw [eR.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have h2 := card_symPair_mul_two N_f
  have h2R : 2 * Module.finrank ℝ (RealSym12Ten4 N_f) = N_f ^ 3 * (N_f + 1) := by
    rw [hR]; nlinarith [show N_f ^ 3 = N_f * (N_f * N_f) by ring]
  refine ⟨by omega, ?_⟩
  rw [eC.finrank_eq, Module.finrank_prod]; omega

/-- Real 3-index tensor space obeying the Abbott–Wise / AJMT `Q_qqq` cyclic identity
`T_{prs} + T_{rps} = T_{srp} + T_{rsp}`. -/
def QqqReal3 (N_f : ℕ) : Submodule ℝ (Fin N_f → Fin N_f → Fin N_f → ℝ) where
  carrier := {T | ∀ p r s, T p r s + T r p s = T s r p + T r s p}
  add_mem' h1 h2 p r s := by simp only [Pi.add_apply]; linarith [h1 p r s, h2 p r s]
  zero_mem' _ _ _ := by simp
  smul_mem' c _ h p r s := by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h p r s

/-- Complex 4-index `Q_qqq` tensor space: `T_{prst} + T_{rpst} = T_{srpt} + T_{rspt}`. -/
def ComplexQqqTen4 (N_f : ℕ) :
    Submodule ℝ (Fin N_f → Fin N_f → Fin N_f → Fin N_f → ℂ) where
  carrier := {T | ∀ p r s t, T p r s t + T r p s t = T s r p t + T r s p t}
  add_mem' h1 h2 p r s t := by
    simp only [Pi.add_apply]; linear_combination h1 p r s t + h2 p r s t
  zero_mem' _ _ _ _ := by simp
  smul_mem' c _ h p r s t := by
    simp only [Pi.smul_apply, Complex.real_smul]; linear_combination (c : ℂ) * h p r s t

/-- Real 4-index `Q_qqq` CP-even / CP-odd subspace. -/
def RealQqqTen4 (N_f : ℕ) :
    Submodule ℝ (Fin N_f → Fin N_f → Fin N_f → Fin N_f → ℝ) where
  carrier := {T | ∀ p r s t, T p r s t + T r p s t = T s r p t + T r s p t}
  add_mem' h1 h2 p r s t := by simp only [Pi.add_apply]; linarith [h1 p r s t, h2 p r s t]
  zero_mem' _ _ _ _ := by simp
  smul_mem' c _ h p r s t := by
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h p r s t

private lemma card_strictPairs_mul_two (n : ℕ) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = n * (n - 1) := by
  have h1 := card_symPair_mul_two n
  have hEq : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n :=
    (Finset.card_bij (s := Finset.univ) (fun (a : Fin n) _ => (a, a))
      (fun _ _ => by simp)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun p hp => ⟨p.1, Finset.mem_univ _,
        Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)).symm.trans (by simp)
  have hd : Disjoint (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2)
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact lt_irrefl _ e2
  have hun : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) := by
    ext ⟨a, b⟩; simp [le_iff_lt_or_eq, or_comm]
  have hC : Fintype.card (SymPair n) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2).card := Fintype.card_subtype _
  rw [hC, hun, Finset.card_union_of_disjoint hd, hEq] at h1
  cases n with | zero => simp | succ k => simp [Nat.mul_succ] at h1 ⊢; omega

private lemma card_strictTriples_mul_six (n : ℕ) :
    6 * (Finset.univ.filter fun q : Fin n × Fin n × Fin n => q.1 < q.2.1 ∧ q.2.1 < q.2.2).card =
      n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    set S := Finset.univ.filter fun q : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) =>
      q.1 < q.2.1 ∧ q.2.1 < q.2.2
    set S_old := S.filter fun q => q.2.2.1 < k
    set S_top := S.filter fun q => q.2.2.1 = k
    have hPart : S = S_old ∪ S_top := by
      ext q; simp only [S_old, S_top, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hq; exact if hlt : q.2.2.1 < k then Or.inl ⟨hq, hlt⟩ else Or.inr ⟨hq, by omega⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hDisj : Disjoint S_old S_top := Finset.disjoint_left.mpr fun q h1 h2 => by
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
    have hOld : S_old.card =
        (Finset.univ.filter fun q : Fin k × Fin k × Fin k => q.1 < q.2.1 ∧ q.2.1 < q.2.2).card :=
      Finset.card_bij (fun q hq =>
        let hlt := (Finset.mem_filter.mp hq).2
        let hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        (⟨q.1.1, by omega⟩, ⟨q.2.1.1, by omega⟩, ⟨q.2.2.1, hlt⟩))
        (fun q hq => by
          have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqS.1, hqS.2⟩)
        (fun a _ b _ h => Prod.ext (Fin.ext (congrArg (fun t => t.1.1) h))
          (Prod.ext (Fin.ext (congrArg (fun t => t.2.1.1) h))
            (Fin.ext (congrArg (fun t => t.2.2.1) h))))
        (fun q hq => ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1.1, by omega⟩, ⟨q.2.2.1, by omega⟩), by
          have hq' := (Finset.mem_filter.mp hq).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'.1, hq'.2⟩, q.2.2.2⟩,
          rfl⟩)
    have hTop : S_top.card = (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card :=
      Finset.card_bij (fun q hq =>
        let heq := (Finset.mem_filter.mp hq).2
        let hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        (⟨q.1.1, by omega⟩, ⟨q.2.1.1, by omega⟩))
        (fun q hq => by
          have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqS.1⟩)
        (fun a ha b hb h => by
          have ea := (Finset.mem_filter.mp ha).2; have eb := (Finset.mem_filter.mp hb).2
          exact Prod.ext (Fin.ext (congrArg (fun t => t.1.1) h))
            (Prod.ext (Fin.ext (congrArg (fun t => t.2.1) h)) (Fin.ext (by omega))))
        (fun p hp => ⟨(⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩, ⟨k, by omega⟩), by
          have hp' := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp', p.2.2⟩, rfl⟩,
          rfl⟩)
    have hPair := card_strictPairs_mul_two k
    rw [hPart, Finset.card_union_of_disjoint hDisj, hOld, hTop]
    cases k with
    | zero => simp at ih hPair ⊢
    | succ m =>
      have hm1 : (m + 1 + 1 - 1) = m + 1 := by omega
      have hm2 : (m + 1 + 1 - 2) = m := by omega
      have hm3 : (m + 1 - 1) = m := by omega
      rw [hm1, hm2]; rw [hm3] at ih hPair
      cases m with
      | zero => simp at ih hPair ⊢
      | succ l =>
        have hl : l + 1 + 1 - 2 = l := by omega
        rw [hl] at ih
        have hAlg : (l + 1 + 1) * (l + 1) * l + 3 * ((l + 1 + 1) * (l + 1)) =
            (l + 1 + 1 + 1) * (l + 1 + 1) * (l + 1) := by ring
        omega

/-- Exact dimension of the `Q_qqq` 3-quark flavor space: `N_f (2 N_f² + 1) / 3`. -/
theorem finrank_qqqReal3 (N_f : ℕ) :
    3 * Module.finrank ℝ (QqqReal3 N_f) = N_f * (2 * N_f ^ 2 + 1) ∧
      Module.finrank ℝ (QqqReal3 N_f) = N_f * (2 * N_f ^ 2 + 1) / 3 := by
  let C1 := {p : Fin N_f × Fin N_f // p.1 ≠ p.2}
  let C2 := {q : Fin N_f × Fin N_f × Fin N_f // q.1 < q.2.1 ∧ q.2.1 < q.2.2}
  let L : (Fin N_f → Fin N_f → Fin N_f → ℝ) →ₗ[ℝ] (C1 → ℝ) × (C2 → ℝ) × (C2 → ℝ) :=
    { toFun := fun T =>
        (fun p => 2 * T p.1.1 p.1.1 p.1.2 - T p.1.1 p.1.2 p.1.1 - T p.1.2 p.1.1 p.1.1,
         fun q => T q.1.1 q.1.2.1 q.1.2.2 + T q.1.2.1 q.1.1 q.1.2.2 -
           T q.1.2.2 q.1.2.1 q.1.1 - T q.1.2.1 q.1.2.2 q.1.1,
         fun q => T q.1.1 q.1.2.1 q.1.2.2 + T q.1.2.1 q.1.1 q.1.2.2 -
           T q.1.2.2 q.1.1 q.1.2.1 - T q.1.1 q.1.2.2 q.1.2.1)
      map_add' := fun _ _ => Prod.ext (funext fun _ => by simp; ring)
        (Prod.ext (funext fun _ => by simp; ring) (funext fun _ => by simp; ring))
      map_smul' := fun _ _ => Prod.ext (funext fun _ => by simp; ring)
        (Prod.ext (funext fun _ => by simp; ring) (funext fun _ => by simp; ring)) }
  have hKer : LinearMap.ker L = QqqReal3 N_f := by
    ext T; rw [LinearMap.mem_ker]
    constructor
    · intro hL p r s
      have h1 : ∀ a b : Fin N_f, a ≠ b → 2 * T a a b = T a b a + T b a a := fun a b hab => by
        have := congrFun (congrArg Prod.fst hL) ⟨(a, b), hab⟩; dsimp [L] at this; linarith
      have h2 : ∀ a b c : Fin N_f, a < b → b < c →
          T a b c + T b a c = T c b a + T b c a ∧ T a b c + T b a c = T c a b + T a c b :=
        fun a b c hab hbc => by
          have e1 := congrFun (congrArg (fun x => x.2.1) hL) ⟨(a, b, c), hab, hbc⟩
          have e2 := congrFun (congrArg (fun x => x.2.2) hL) ⟨(a, b, c), hab, hbc⟩
          dsimp [L] at e1 e2; exact ⟨by linarith, by linarith⟩
      by_cases hpr : p = r
      · subst hpr; by_cases hps : p = s
        · subst hps; rfl
        · linarith [h1 p s hps]
      · by_cases hps : p = s
        · subst hps; ring
        · by_cases hrs : r = s
          · subst hrs; linarith [h1 r p (Ne.symm hpr)]
          · rcases lt_or_gt_of_ne hpr with h12 | h21 <;>
              rcases lt_or_gt_of_ne hps with h13 | h31 <;>
              rcases lt_or_gt_of_ne hrs with h23 | h32
            · linarith [(h2 p r s h12 h23).1]
            · have ⟨e1, e2⟩ := h2 p s r h13 h32; linarith
            · exact absurd (lt_trans h12 h23) (lt_asymm h31)
            · have ⟨e1, e2⟩ := h2 s p r h31 h12; linarith
            · have ⟨e1, e2⟩ := h2 r p s h21 h13; linarith
            · exact absurd (lt_trans h21 h13) (lt_asymm h32)
            · have ⟨e1, e2⟩ := h2 r s p h23 h31; linarith
            · have ⟨e1, e2⟩ := h2 s r p h32 h21; linarith
    · intro hT
      refine Prod.ext (funext fun ⟨⟨a, b⟩, _⟩ => by dsimp [L]; linarith [hT a a b])
        (Prod.ext (funext fun ⟨⟨a, b, c⟩, _⟩ => by dsimp [L]; linarith [hT a b c])
          (funext fun ⟨⟨a, b, c⟩, _⟩ => by dsimp [L]; linarith [hT b a c]))
  have hSurj : Function.Surjective L := fun ⟨u, v, w⟩ => by
    let T : Fin N_f → Fin N_f → Fin N_f → ℝ := fun p r s =>
      if h1 : p = r ∧ p ≠ s then u ⟨(p, s), h1.2⟩ / 2
      else if h2 : s < r ∧ r < p then -v ⟨(s, r, p), h2.1, h2.2⟩
      else if h3 : r < s ∧ s < p then -w ⟨(r, s, p), h3.1, h3.2⟩
      else 0
    have hT0 : ∀ p r s, ¬(p = r ∧ p ≠ s) → ¬(s < r ∧ r < p) → ¬(r < s ∧ s < p) → T p r s = 0 :=
      fun p r s h1 h2 h3 => by simp [T, h1, h2, h3]
    refine ⟨T, Prod.ext (funext fun ⟨⟨a, b⟩, hab⟩ => ?_)
      (Prod.ext (funext fun ⟨⟨a, b, c⟩, hab, hbc⟩ => ?_)
        (funext fun ⟨⟨a, b, c⟩, hab, hbc⟩ => ?_))⟩
    · dsimp only at hab
      have h1 : T a a b = u ⟨(a, b), hab⟩ / 2 := by simp [T, hab]
      have h2 : T a b a = 0 := hT0 a b a (fun h => hab h.1) (fun h => by omega) (fun h => by omega)
      have h3 : T b a a = 0 := hT0 b a a (fun h => hab h.1.symm) (fun h => by omega) (fun h => by omega)
      dsimp [L]; rw [h1, h2, h3]; ring
    · dsimp only at hab hbc
      have h1 : T a b c = 0 := hT0 a b c (fun h => by omega) (fun h => by omega) (fun h => by omega)
      have h2 : T b a c = 0 := hT0 b a c (fun h => by omega) (fun h => by omega) (fun h => by omega)
      have h3 : T c b a = -v ⟨(a, b, c), hab, hbc⟩ := by
        have hn1 : ¬(c = b ∧ c ≠ a) := fun h => by omega
        simp [T, hn1, hab, hbc]
      have h4 : T b c a = 0 := hT0 b c a (fun h => by omega) (fun h => by omega) (fun h => by omega)
      dsimp [L]; rw [h1, h2, h3, h4]; ring
    · dsimp only at hab hbc
      have h1 : T a b c = 0 := hT0 a b c (fun h => by omega) (fun h => by omega) (fun h => by omega)
      have h2 : T b a c = 0 := hT0 b a c (fun h => by omega) (fun h => by omega) (fun h => by omega)
      have h3 : T c a b = -w ⟨(a, b, c), hab, hbc⟩ := by
        have hn1 : ¬(c = a ∧ c ≠ b) := fun h => by omega
        have hn2 : ¬(b < a ∧ a < c) := fun h => by omega
        simp [T, hn1, hn2, hab, hbc]
      have h4 : T a c b = 0 := hT0 a c b (fun h => by omega) (fun h => by omega) (fun h => by omega)
      dsimp [L]; rw [h1, h2, h3, h4]; ring
  have hRN := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, hKer] at hRN
  have hDom : Module.finrank ℝ (Fin N_f → Fin N_f → Fin N_f → ℝ) = N_f ^ 3 := by
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self]; ring
  have hC1 : Fintype.card C1 = N_f * (N_f - 1) := by
    rw [Fintype.card_subtype]
    have hEq : (Finset.univ.filter fun p : Fin N_f × Fin N_f => p.1 = p.2).card = N_f :=
      (Finset.card_bij (s := Finset.univ) (fun (a : Fin N_f) _ => (a, a)) (fun _ _ => by simp)
        (fun _ _ _ _ h => (Prod.mk.inj h).1)
        (fun p hp => ⟨p.1, Finset.mem_univ _,
          Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)).symm.trans (by simp)
    have hPart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N_f × Fin N_f)))
      (p := fun p => p.1 = p.2)
    rw [hEq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hPart
    cases N_f with | zero => simp | succ k => simp [Nat.mul_succ] at hPart ⊢; omega
  have hC2 := card_strictTriples_mul_six N_f
  have hTar : Module.finrank ℝ ((C1 → ℝ) × (C2 → ℝ) × (C2 → ℝ)) =
      Fintype.card C1 + 2 * Fintype.card C2 := by
    simp only [Module.finrank_prod, Module.finrank_pi]; ring
  rw [hTar, hDom, hC1, show Fintype.card C2 =
    (Finset.univ.filter fun q : Fin N_f × Fin N_f × Fin N_f => q.1 < q.2.1 ∧ q.2.1 < q.2.2).card
    from Fintype.card_subtype _] at hRN
  have h3 : 3 * Module.finrank ℝ (QqqReal3 N_f) = N_f * (2 * N_f ^ 2 + 1) := by
    cases N_f with
    | zero => simp at hRN ⊢; omega
    | succ k =>
      cases k with
      | zero => simp at hRN hC2 ⊢; omega
      | succ m =>
        have hm1 : m + 1 + 1 - 1 = m + 1 := by omega
        have hm2 : m + 1 + 1 - 2 = m := by omega
        rw [hm1] at hRN; rw [hm1, hm2] at hC2
        have hAlg : 3 * (m + 1 + 1) ^ 3 =
            3 * ((m + 1 + 1) * (m + 1)) + (m + 1 + 1) * (m + 1) * m +
              (m + 1 + 1) * (2 * (m + 1 + 1) ^ 2 + 1) := by ring
        omega
  exact ⟨h3, by omega⟩

theorem finrank_complexQqqTen4 (N_f : ℕ) :
    Module.finrank ℝ (RealQqqTen4 N_f) = N_f ^ 2 * (2 * N_f ^ 2 + 1) / 3 ∧
      Module.finrank ℝ (ComplexQqqTen4 N_f) = 2 * (N_f ^ 2 * (2 * N_f ^ 2 + 1) / 3) := by
  let eR : RealQqqTen4 N_f ≃ₗ[ℝ] (Fin N_f → QqqReal3 N_f) :=
    { toFun := fun T t => ⟨fun p r s => T.1 p r s t, fun p r s => T.2 p r s t⟩
      invFun := fun f => ⟨fun p r s t => (f t).1 p r s, fun p r s t => (f t).2 p r s⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eC : ComplexQqqTen4 N_f ≃ₗ[ℝ] RealQqqTen4 N_f × RealQqqTen4 N_f :=
    { toFun := fun T =>
        (⟨fun p r s t => (T.1 p r s t).re, fun p r s t => by
            simpa using congrArg Complex.re (T.2 p r s t)⟩,
         ⟨fun p r s t => (T.1 p r s t).im, fun p r s t => by
            simpa using congrArg Complex.im (T.2 p r s t)⟩)
      invFun := fun P =>
        ⟨fun p r s t => (P.1.1 p r s t : ℂ) + (P.2.1 p r s t : ℂ) * Complex.I,
         fun p r s t => by
           apply Complex.ext <;> simp [P.1.2 p r s t, P.2.2 p r s t]⟩
      map_add' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun c T => Prod.ext
        (Subtype.ext <| funext fun p => funext fun r => funext fun s => funext fun t => by
          simp [Complex.real_smul])
        (Subtype.ext <| funext fun p => funext fun r => funext fun s => funext fun t => by
          simp [Complex.real_smul])
      left_inv := fun T => Subtype.ext <| funext fun p => funext fun r => funext fun s =>
        funext fun t => Complex.re_add_im (T.1 p r s t)
      right_inv := fun P => Prod.ext
        (Subtype.ext <| funext fun _ => funext fun _ => funext fun _ => funext fun _ => by simp)
        (Subtype.ext <| funext fun _ => funext fun _ => funext fun _ => funext fun _ => by simp) }
  have h3 := (finrank_qqqReal3 N_f).1
  have hR : Module.finrank ℝ (RealQqqTen4 N_f) = N_f * Module.finrank ℝ (QqqReal3 N_f) := by
    rw [eR.finrank_eq, Module.finrank_pi_fintype]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h3R : 3 * Module.finrank ℝ (RealQqqTen4 N_f) = N_f ^ 2 * (2 * N_f ^ 2 + 1) := by
    rw [hR]; nlinarith [show N_f ^ 2 = N_f * N_f by ring]
  refine ⟨by omega, ?_⟩
  rw [eC.finrank_eq, Module.finrank_prod]; omega

end
end EverythingIsALie.Parameters
