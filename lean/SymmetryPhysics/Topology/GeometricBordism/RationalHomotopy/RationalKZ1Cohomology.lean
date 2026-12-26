/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalSerreE2AndExact

/-!
# Rational Cohomology of `K(ℤ, 1)`

Computes the normalized rational cohomology of the Eilenberg–MacLane simplicial set
`simplicialEM ℤ 1` in all degrees using adjacent-edge coordinates `K(ℤ, 1)_q ≃ (Fin q → ℤ)` and an
explicit signed normalized cochain contracting homotopy:

1. `em_Z_one_ratNormCohomology_zero : RatNormCohomology (simplicialEM ℤ 1) 0 ≃ₗ[ℚ] ℚ` (sending the
   unit class `1` to `1`).
2. `em_Z_one_ratNormCohomology_one : RatNormCohomology (simplicialEM ℤ 1) 1 ≃ₗ[ℚ] ℚ` (sending the
   canonical generator `kz1RatGen` to `1`).
3. `em_Z_one_ratNormCohomology_vanish : ∀ m : ℕ, Subsingleton (RatNormCohomology (simplicialEM ℤ 1) (m + 2))`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.RationalSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalKZ

private abbrev KZ1 : SSet.{0} := simplicialEM ℤ 1

/-! ### 1. Adjacent-Edge Coordinates on `K(ℤ, 1)` -/

private def pairSimp (q : ℕ) (a b : Fin (q + 1)) (hab : a ≤ b) : (Δ[q] : SSet.{0}) _⦋1⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋1⦌)
    ⟨fun x => if x = 0 then a else b, fun x y hxy => by fin_cases x <;> fin_cases y <;> simp [hab] at hxy ⊢⟩

private def edgeSimp (q : ℕ) (i : Fin q) : (Δ[q] : SSet.{0}) _⦋1⦌ :=
  pairSimp q i.castSucc i.succ (Fin.le_iff_val_le_val.mpr (Nat.le_succ _))

private def tripleSimp (q : ℕ) (a b c : Fin (q + 1)) (hab : a ≤ b) (hbc : b ≤ c) : (Δ[q] : SSet.{0}) _⦋2⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋2⦌)
    ⟨fun x => if x = 0 then a else if x = 1 then b else c, fun x y hxy => by
      fin_cases x <;> fin_cases y <;> simp [hab, hbc, le_trans hab hbc] at hxy ⊢⟩

private def em1Adj {q : ℕ} (α : KZ1 _⦋q⦌) (i : Fin q) : ℤ := α.1 (edgeSimp q i)

private def prefixSum {q : ℕ} (v : Fin q → ℤ) (r : Fin (q + 1)) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin q => j.1 < r.1), v j

private lemma prefixSum_succ {q : ℕ} (v : Fin q → ℤ) (i : Fin q) :
    prefixSum v i.succ = prefixSum v i.castSucc + v i := by
  unfold prefixSum
  have hfilt : Finset.univ.filter (fun j : Fin q => j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin q => j.1 < i.castSucc.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff]
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

private lemma em1_cocycle_triple {q : ℕ} (α : KZ1 _⦋q⦌) (a b c : Fin (q + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    α.1 (pairSimp q a c (le_trans hab hbc)) = α.1 (pairSimp q a b hab) + α.1 (pairSimp q b c hbc) := by
  have h := congrFun α.2 (tripleSimp q a b c hab hbc)
  simp only [SimplicialEM.coboundary_apply, Pi.zero_apply] at h; rw [Fin.sum_univ_three] at h
  have h0 : (Δ[q] : SSet.{0}).δ 0 (tripleSimp q a b c hab hbc) = pairSimp q b c hbc := SSet.stdSimplex.ext _ _ fun x => by fin_cases x <;> rfl
  have h1 : (Δ[q] : SSet.{0}).δ 1 (tripleSimp q a b c hab hbc) = pairSimp q a c (le_trans hab hbc) := SSet.stdSimplex.ext _ _ fun x => by fin_cases x <;> rfl
  have h2 : (Δ[q] : SSet.{0}).δ 2 (tripleSimp q a b c hab hbc) = pairSimp q a b hab := SSet.stdSimplex.ext _ _ fun x => by fin_cases x <;> rfl
  rw [h0, h1, h2] at h; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, show (-1 : ℤ) ^ 2 = 1 by decide] at h; omega

private lemma em1_apply_eq_prefixSum {q : ℕ} (α : KZ1 _⦋q⦌) (φ : (Δ[q] : SSet.{0}) _⦋1⦌) :
    α.1 φ = prefixSum (em1Adj α) (φ 1) - prefixSum (em1Adj α) (φ 0) := by
  have hle : φ 0 ≤ φ 1 := SSet.stdSimplex.monotone_apply φ (by decide)
  have hφ : φ = pairSimp q (φ 0) (φ 1) hle := SSet.stdSimplex.ext _ _ fun x => by fin_cases x <;> rfl
  rw [hφ]
  suffices ∀ (d : ℕ) (a b : Fin (q + 1)) (hab : a ≤ b), b.1 - a.1 = d →
      α.1 (pairSimp q a b hab) = prefixSum (em1Adj α) b - prefixSum (em1Adj α) a from
    this ((φ 1).1 - (φ 0).1) (φ 0) (φ 1) hle rfl
  intro d; induction d with
  | zero =>
    intro a b hab hd
    have hba : a = b := Fin.ext (by have := Fin.le_iff_val_le_val.mp hab; omega)
    subst hba; rw [sub_self]; have h := em1_cocycle_triple α a a a le_rfl le_rfl; omega
  | succ d ih =>
    intro a b hab hd
    have hlt : a.1 < b.1 := by have := Fin.le_iff_val_le_val.mp hab; omega
    let i : Fin q := ⟨b.1 - 1, by omega⟩
    have hi_succ : i.succ = b := Fin.ext (by change b.1 - 1 + 1 = b.1; omega)
    have hle1 : a ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (by change a.1 ≤ b.1 - 1; omega)
    have hle2 : i.castSucc ≤ b := Fin.le_iff_val_le_val.mpr (by change b.1 - 1 ≤ b.1; omega)
    rw [em1_cocycle_triple α a i.castSucc b hle1 hle2, ih a i.castSucc hle1 (by change b.1 - 1 - a.1 = d; omega)]
    have hedge : pairSimp q i.castSucc b hle2 = edgeSimp q i :=
      SSet.stdSimplex.ext _ _ fun x => by fin_cases x; rfl; exact hi_succ.symm
    rw [hedge, ← hi_succ, prefixSum_succ]; change _ + em1Adj α i = _; omega

private def em1OfAdj (q : ℕ) (v : Fin q → ℤ) : KZ1 _⦋q⦌ :=
  ⟨fun φ => prefixSum v (φ 1) - prefixSum v (φ 0), funext fun σ => by
    simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]; rw [Fin.sum_univ_three]
    change (1 : ℤ) • (prefixSum v (σ 2) - prefixSum v (σ 1)) +
      (-1 : ℤ) • (prefixSum v (σ 2) - prefixSum v (σ 0)) +
      (1 : ℤ) • (prefixSum v (σ 1) - prefixSum v (σ 0)) = 0
    simp⟩

private def em1Equiv (q : ℕ) : KZ1 _⦋q⦌ ≃ (Fin q → ℤ) where
  toFun := em1Adj
  invFun := em1OfAdj q
  left_inv α := Subtype.ext (funext fun φ => (em1_apply_eq_prefixSum α φ).symm)
  right_inv v := funext fun i => by change prefixSum v i.succ - prefixSum v i.castSucc = v i; rw [prefixSum_succ]; omega

private lemma em1Adj_ofAdj {q : ℕ} (v : Fin q → ℤ) : em1Adj (em1OfAdj q v) = v := (em1Equiv q).apply_symm_apply v

private lemma em1Adj_δ {q : ℕ} (i : Fin (q + 2)) (α : KZ1 _⦋q + 1⦌) (j : Fin q) :
    em1Adj (KZ1.δ i α) j = prefixSum (em1Adj α) (i.succAbove j.succ) - prefixSum (em1Adj α) (i.succAbove j.castSucc) := by
  change α.1 ((SSet.stdSimplex.δ i).app (op ⦋1⦌) (edgeSimp q j)) = _; rw [em1_apply_eq_prefixSum]; rfl

private lemma kz1_δ_zero {q : ℕ} (x : ℤ) (v : Fin q → ℤ) :
    KZ1.δ 0 (em1OfAdj (q + 1) (Fin.cons x v)) = em1OfAdj q v := by
  apply (em1Equiv q).injective; funext j
  change em1Adj (KZ1.δ 0 (em1OfAdj (q + 1) (Fin.cons x v))) j = em1Adj (em1OfAdj q v) j
  rw [em1Adj_δ, em1Adj_ofAdj, em1Adj_ofAdj]
  change prefixSum (Fin.cons x v) j.succ.succ - prefixSum (Fin.cons x v) j.castSucc.succ = v j
  rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl, prefixSum_succ]; simp

private lemma kz1_δ_one {q : ℕ} (x y : ℤ) (v : Fin q → ℤ) :
    KZ1.δ 1 (em1OfAdj (q + 2) (Fin.cons x (Fin.cons y v))) = em1OfAdj (q + 1) (Fin.cons (x + y) v) := by
  apply (em1Equiv (q + 1)).injective; funext j
  change em1Adj (KZ1.δ 1 (em1OfAdj (q + 2) (Fin.cons x (Fin.cons y v)))) j = em1Adj (em1OfAdj (q + 1) (Fin.cons (x + y) v)) j
  rw [em1Adj_δ, em1Adj_ofAdj, em1Adj_ofAdj]
  refine Fin.cases ?_ (fun r => ?_) j
  · rw [show (1 : Fin (q + 3)).succAbove (0 : Fin (q + 1)).castSucc = (0 : Fin (q + 2)).castSucc from Fin.ext (by simp [Fin.succAbove]),
      show (1 : Fin (q + 3)).succAbove (0 : Fin (q + 1)).succ = (1 : Fin (q + 2)).succ from Fin.ext (by simp [Fin.succAbove]),
      prefixSum_succ, show (1 : Fin (q + 2)).castSucc = (0 : Fin (q + 2)).succ from Fin.ext rfl, prefixSum_succ]; simp; omega
  · rw [show (1 : Fin (q + 3)).succAbove r.succ.castSucc = r.succ.succ.castSucc from Fin.ext (by simp [Fin.succAbove, Fin.lt_def]),
      show (1 : Fin (q + 3)).succAbove r.succ.succ = r.succ.succ.succ from Fin.ext (by simp [Fin.succAbove, Fin.lt_def]),
      prefixSum_succ]; simp

private lemma kz1_δ_succ_succ {q : ℕ} (r : Fin (q + 1)) (x : ℤ) (v : Fin (q + 1) → ℤ) :
    KZ1.δ r.succ.succ (em1OfAdj (q + 2) (Fin.cons x v)) =
      em1OfAdj (q + 1) (Fin.cons x (em1Adj (KZ1.δ r.succ (em1OfAdj (q + 1) v)))) := by
  have hps : ∀ (t : Fin (q + 2)), prefixSum (Fin.cons x v) t.succ = x + prefixSum v t := fun t => by
    induction t using Fin.induction with
    | zero => rw [show (0 : Fin (q + 2)).succ = (0 : Fin (q + 2)).succ from rfl, prefixSum_succ]; simp [prefixSum]
    | succ k ih => rw [prefixSum_succ, prefixSum_succ, show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl, ih]; simp; omega
  apply (em1Equiv (q + 1)).injective; funext j
  change em1Adj (KZ1.δ r.succ.succ (em1OfAdj (q + 2) (Fin.cons x v))) j =
    em1Adj (em1OfAdj (q + 1) (Fin.cons x (em1Adj (KZ1.δ r.succ (em1OfAdj (q + 1) v))))) j
  rw [em1Adj_δ, em1Adj_ofAdj, em1Adj_ofAdj]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [show r.succ.succ.succAbove (0 : Fin (q + 1)).castSucc = (0 : Fin (q + 2)).castSucc from Fin.ext (by simp [Fin.succAbove]),
      show r.succ.succ.succAbove (0 : Fin (q + 1)).succ = (0 : Fin (q + 2)).succ from Fin.ext (by simp [Fin.succAbove, Fin.lt_def]),
      prefixSum_succ]; simp
  · rw [Fin.cons_succ, em1Adj_δ, em1Adj_ofAdj]
    have h1 : r.succ.succ.succAbove k.succ.succ = (r.succ.succAbove k.succ).succ :=
      Fin.ext (by simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> simp <;> omega)
    have h0 : r.succ.succ.succAbove k.succ.castSucc = (r.succ.succAbove k.castSucc).succ :=
      Fin.ext (by simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> simp <;> omega)
    rw [h1, h0, hps, hps]; omega

private lemma em1_mem_degenerate_iff {q : ℕ} (α : KZ1 _⦋q + 1⦌) :
    α ∈ KZ1.degenerate (q + 1) ↔ ∃ r : Fin (q + 1), em1Adj α r = 0 := by
  constructor
  · rintro ⟨m, hm, φ, τ, hτ⟩
    have hex : ∃ r : Fin (q + 1), φ.toOrderHom r.castSucc = φ.toOrderHom r.succ := by
      by_contra hall; push Not at hall
      have hmono : ∀ k : Fin (q + 2), k.1 ≤ (φ.toOrderHom k).1 := fun k => by
        induction k using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ r ih =>
          have hle := φ.toOrderHom.monotone (show r.castSucc ≤ r.succ by simp [Fin.le_iff_val_le_val])
          have hlt : (φ.toOrderHom r.castSucc).1 < (φ.toOrderHom r.succ).1 := lt_of_le_of_ne hle (fun h => hall r (Fin.ext h))
          simp only [Fin.val_succ, Fin.val_castSucc] at hlt ih ⊢; omega
      have hlast := hmono (Fin.last (q + 1)); have hlt := (φ.toOrderHom (Fin.last (q + 1))).2
      rw [Fin.val_last] at hlast; change _ < m + 1 at hlt; omega
    rcases hex with ⟨r, hr⟩; refine ⟨r, ?_⟩
    rw [← hτ]; change τ.1 ((SSet.stdSimplex.map φ).app (op ⦋1⦌) (edgeSimp (q + 1) r)) = 0
    rw [em1_apply_eq_prefixSum]
    have h01 : ((SSet.stdSimplex.map φ).app (op ⦋1⦌) (edgeSimp (q + 1) r)) 0 = ((SSet.stdSimplex.map φ).app (op ⦋1⦌) (edgeSimp (q + 1) r)) 1 := hr
    rw [h01, sub_self]
  · rintro ⟨r, hr⟩
    let v' : Fin q → ℤ := fun j => if j.1 < r.1 then em1Adj α j.castSucc else em1Adj α j.succ
    refine ⟨q, Nat.lt_succ_self q, SimplexCategory.σ r, em1OfAdj q v', ?_⟩
    apply (em1Equiv (q + 1)).injective; funext i
    change (em1OfAdj q v').1 ((SSet.stdSimplex.map (SimplexCategory.σ r)).app (op ⦋1⦌) (edgeSimp (q + 1) i)) = em1Adj α i
    change prefixSum v' (Fin.predAbove r i.succ) - prefixSum v' (Fin.predAbove r i.castSucc) = em1Adj α i
    have hpa : ∀ x : Fin (q + 2), (Fin.predAbove r x).1 = if x.1 ≤ r.1 then x.1 else x.1 - 1 := fun x => by
      by_cases hx : x.1 ≤ r.1
      · rw [if_pos hx, Fin.predAbove_of_le_castSucc r x (Fin.le_iff_val_le_val.mpr hx)]; rfl
      · rw [if_neg hx, Fin.predAbove_of_castSucc_lt r x (Fin.lt_def.mpr (by change r.1 < x.1; omega))]; rfl
    by_cases hlt : i.1 < r.1
    · have h0 : Fin.predAbove r i.castSucc = (⟨i.1, by omega⟩ : Fin q).castSucc := Fin.ext (by rw [hpa, if_pos (by simp; omega)]; rfl)
      have h1 : Fin.predAbove r i.succ = (⟨i.1, by omega⟩ : Fin q).succ := Fin.ext (by rw [hpa, if_pos (by simp; omega)]; rfl)
      rw [h0, h1, prefixSum_succ]; dsimp only [v']; rw [if_pos hlt]
      have : (⟨i.1, by omega⟩ : Fin q).castSucc = i := Fin.ext rfl; rw [this]; omega
    · by_cases heq : i.1 = r.1
      · have h01 : Fin.predAbove r i.succ = Fin.predAbove r i.castSucc :=
          Fin.ext (by rw [hpa, hpa, if_neg (by simp; omega), if_pos (by simp; omega)]; simp)
        rw [h01, sub_self, show i = r from Fin.ext heq, hr]
      · have h0 : Fin.predAbove r i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin q).castSucc := Fin.ext (by rw [hpa, if_neg (by simp; omega)]; rfl)
        have h1 : Fin.predAbove r i.succ = (⟨i.1 - 1, by omega⟩ : Fin q).succ := Fin.ext (by rw [hpa, if_neg (by simp; omega)]; simp; omega)
        rw [h0, h1, prefixSum_succ]; dsimp only [v']; rw [if_neg (by omega)]
        have : (⟨i.1 - 1, by omega⟩ : Fin q).succ = i := Fin.ext (by simp; omega); rw [this]; omega

/-! ### 2. Signed Interval Sums and Normalized Contracting Homotopy over `ℚ` -/

private def intSum (a : ℤ) (f : ℤ → ℚ) : ℚ :=
  if 0 ≤ a then ∑ k ∈ Finset.Ico 0 a, f k else -(∑ k ∈ Finset.Ico a 0, f k)

private lemma intSum_zero (f : ℤ → ℚ) : intSum 0 f = 0 := by simp [intSum]

private lemma intSum_eq_zero_of_eq (a : ℤ) {f : ℤ → ℚ} (hf : ∀ k, f k = 0) : intSum a f = 0 := by
  unfold intSum; split_ifs <;> simp [hf]

private lemma intSum_add (a : ℤ) (f g : ℤ → ℚ) : intSum a (fun k => f k + g k) = intSum a f + intSum a g := by
  unfold intSum; split_ifs; · exact Finset.sum_add_distrib
  · rw [Finset.sum_add_distrib]; ring

private lemma intSum_sub (a : ℤ) (f g : ℤ → ℚ) : intSum a (fun k => f k - g k) = intSum a f - intSum a g := by
  unfold intSum; split_ifs
  · exact Finset.sum_sub_distrib _ _
  · exact (congrArg Neg.neg (Finset.sum_sub_distrib _ _)).trans (by ring)

private lemma intSum_smul (a : ℤ) (c : ℚ) (f : ℤ → ℚ) : intSum a (fun k => c * f k) = c * intSum a f := by
  unfold intSum; split_ifs <;> simp [Finset.mul_sum]

private lemma intSum_finset_sum {ι : Type*} (s : Finset ι) (a : ℤ) (f : ι → ℤ → ℚ) :
    intSum a (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, intSum a (f i) := by
  unfold intSum; split_ifs
  · exact Finset.sum_comm
  · rw [Finset.sum_comm, Finset.sum_neg_distrib]

private def chiInt (a j : ℤ) : ℚ :=
  if 0 ≤ a then (if j ∈ Finset.Ico 0 a then 1 else 0) else (if j ∈ Finset.Ico a 0 then -1 else 0)

private lemma chiInt_eq (a j : ℤ) : chiInt a j = (if 0 ≤ j then (1 : ℚ) else 0) - (if a ≤ j then (1 : ℚ) else 0) := by
  unfold chiInt; split_ifs with h1 h2 h3 h4 h5 h6 <;> simp only [Finset.mem_Ico] at * <;> first | omega | norm_num

private lemma intSum_eq_sum_chi (a : ℤ) {S : Finset ℤ} (hS : (if 0 ≤ a then Finset.Ico 0 a else Finset.Ico a 0) ⊆ S) (f : ℤ → ℚ) :
    intSum a f = ∑ j ∈ S, chiInt a j * f j := by
  unfold intSum chiInt
  split_ifs with ha
  · rw [if_pos ha] at hS; rw [← Finset.sum_subset hS (fun j _ hj => by simp [hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  · rw [if_neg ha] at hS; rw [← Finset.sum_neg_distrib, ← Finset.sum_subset hS (fun j _ hj => by simp [hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [hj]

private lemma intSum_shift (a b : ℤ) (f : ℤ → ℚ) :
    intSum (a + b) f - intSum b f = intSum a (fun k => f (k + b)) := by
  let I : ℤ → Finset ℤ := fun x => if 0 ≤ x then Finset.Ico 0 x else Finset.Ico x 0
  let S : Finset ℤ := I (a + b) ∪ (I b ∪ (I a).image (· + b))
  have h1 : I (a + b) ⊆ S := Finset.subset_union_left
  have h2 : I b ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
  have h3 : (I a).image (· + b) ⊆ S := Finset.subset_union_right.trans Finset.subset_union_right
  have hR : intSum a (fun k => f (k + b)) = ∑ j ∈ S, chiInt a (j - b) * f j := by
    have him : intSum a (fun k => f (k + b)) = ∑ j ∈ (I a).image (· + b), chiInt a (j - b) * f j := by
      rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
      rw [intSum_eq_sum_chi a (le_refl (I a))]; refine Finset.sum_congr rfl fun k _ => by simp
    rw [him, ← Finset.sum_subset h3]
    intro j _ hj
    have hnot : j - b ∉ I a := fun h => hj (Finset.mem_image.mpr ⟨j - b, h, sub_add_cancel j b⟩)
    have hchi0 : chiInt a (j - b) = 0 := by
      unfold chiInt; dsimp only [I] at hnot; split_ifs with ha <;> simp_all
    rw [hchi0, zero_mul]
  rw [intSum_eq_sum_chi (a + b) h1, intSum_eq_sum_chi b h2, hR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul]; congr 1
  rw [chiInt_eq, chiInt_eq, chiInt_eq, if_congr (sub_nonneg : 0 ≤ j - b ↔ b ≤ j) rfl rfl,
    if_congr (le_sub_iff_add_le : a ≤ j - b ↔ a + b ≤ j) rfl rfl]; ring

private lemma intSum_telescope (a : ℤ) (f : ℤ → ℚ) : intSum a (fun k => f (k + 1) - f k) = f a - f 0 := by
  by_cases ha : 0 ≤ a
  · lift a to ℕ using ha; unfold intSum; rw [if_pos (Int.natCast_nonneg a)]
    induction a with
    | zero => simp
    | succ n ih =>
      have hico : Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert (n : ℤ) (Finset.Ico (0 : ℤ) (n : ℤ)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]; omega
      rw [hico, Finset.sum_insert (by simp), ih]; push_cast; ring
  · have hneg : 0 ≤ -a := by omega
    lift -a to ℕ using hneg with n hn
    have ha_eq : a = -(n : ℤ) := by omega
    subst ha_eq; unfold intSum; rw [if_neg ha]
    suffices ∀ m : ℕ, -(∑ k ∈ Finset.Ico (-(m : ℤ)) 0, (f (k + 1) - f k)) = f (-(m : ℤ)) - f 0 from this n
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hico : Finset.Ico (-((m + 1 : ℕ) : ℤ)) 0 = insert (-((m + 1 : ℕ) : ℤ)) (Finset.Ico (-(m : ℤ)) 0) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]; omega
      rw [hico, Finset.sum_insert (by simp [Finset.mem_Ico]), show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; omega, neg_add, ih]; ring

private def ratKz1Homotopy (m : ℕ) (α : RatNormCochain KZ1 (m + 2)) : RatNormCochain KZ1 (m + 1) :=
  ⟨fun σ => intSum (em1Adj σ 0) fun k =>
      α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (fun j : Fin m => em1Adj σ j.succ)))),
   fun σ hσ => by
    dsimp only; rcases (em1_mem_degenerate_iff σ).mp hσ with ⟨r, hr⟩
    refine Fin.cases (fun hr0 => ?_) (fun j hrj => ?_) r hr
    · rw [hr0, intSum_zero]
    · refine intSum_eq_zero_of_eq _ fun k => α.2 _ ((em1_mem_degenerate_iff _).mpr ⟨j.succ.succ, ?_⟩)
      rw [show em1Adj (em1OfAdj (m + 2) _) j.succ.succ = em1Adj σ j.succ from
        congrFun ((em1Equiv (m + 2)).apply_symm_apply _) j.succ.succ]; exact hrj⟩

private lemma ratKz1Homotopy_spec (m : ℕ) (α : RatNormCochain KZ1 (m + 2)) :
    (ratNormCoboundary KZ1 (m + 1) (ratKz1Homotopy m α)).1 + (ratKz1Homotopy (m + 1) (ratNormCoboundary KZ1 (m + 2) α)).1 = -α.1 := by
  funext σ
  let a : ℤ := em1Adj σ 0; let b : ℤ := em1Adj σ 1; let w : Fin m → ℤ := fun j => em1Adj σ j.succ.succ
  have hσ : σ = em1OfAdj (m + 2) (Fin.cons a (Fin.cons b w)) :=
    (em1Equiv (m + 2)).injective <| funext fun x => by
      change em1Adj σ x = em1Adj (em1OfAdj (m + 2) (Fin.cons a (Fin.cons b w))) x
      rw [em1Adj_ofAdj]; refine Fin.cases rfl (fun y => Fin.cases rfl (fun _ => rfl) y) x
  have hval : ∀ (x : ℤ) (v : Fin m → ℤ), (ratKz1Homotopy m α).1 (em1OfAdj (m + 1) (Fin.cons x v)) =
      intSum x fun k => α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k v))) := fun x v => by
    change intSum (em1Adj (em1OfAdj (m + 1) (Fin.cons x v)) 0) _ = _; rw [em1Adj_ofAdj]; rfl
  have h1_eq : ∀ k : ℕ, (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := fun _ => rfl
  have hL : (ratNormCoboundary KZ1 (m + 1) (ratKz1Homotopy m α)).1 σ =
      intSum b (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k w)))) -
      intSum (a + b) (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k w)))) +
      ∑ r : Fin (m + 1), (-1 : ℚ) ^ r.val * intSum a (fun k =>
        α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (em1Adj (KZ1.δ r.succ (em1OfAdj (m + 1) (Fin.cons b w)))))))) := by
    change ∑ i : Fin (m + 3), (-1 : ℚ) ^ i.val * (ratKz1Homotopy m α).1 (KZ1.δ i σ) = _
    rw [hσ, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg_one, neg_one_mul]
    rw [kz1_δ_zero, h1_eq (m + 1), kz1_δ_one, hval, hval, ← sub_eq_add_neg]; congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [kz1_δ_succ_succ, hval, neg_neg]
  have hR : (ratKz1Homotopy (m + 1) (ratNormCoboundary KZ1 (m + 2) α)).1 σ =
      intSum a (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons k (Fin.cons b w))) - α.1 (em1OfAdj (m + 2) (Fin.cons (k + 1) (Fin.cons b w)))) +
      intSum a (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons (k + b) w)))) -
      ∑ r : Fin (m + 1), (-1 : ℚ) ^ r.val * intSum a (fun k =>
        α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (em1Adj (KZ1.δ r.succ (em1OfAdj (m + 1) (Fin.cons b w)))))))) := by
    have hbw : (fun j : Fin (m + 1) => em1Adj σ j.succ) = Fin.cons b w :=
      funext fun j => Fin.cases rfl (fun _ => rfl) j
    change intSum a (fun k => ∑ i : Fin (m + 4), (-1 : ℚ) ^ i.val *
        α.1 (KZ1.δ i (em1OfAdj (m + 3) (Fin.cons 1 (Fin.cons k (fun j : Fin (m + 1) => em1Adj σ j.succ)))))) = _
    rw [hbw]
    have hterm : ∀ k : ℤ, (∑ i : Fin (m + 4), (-1 : ℚ) ^ i.val * α.1 (KZ1.δ i (em1OfAdj (m + 3) (Fin.cons 1 (Fin.cons k (Fin.cons b w)))))) =
        (α.1 (em1OfAdj (m + 2) (Fin.cons k (Fin.cons b w))) - α.1 (em1OfAdj (m + 2) (Fin.cons (k + 1) (Fin.cons b w)))) +
        α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons (k + b) w))) -
        ∑ r : Fin (m + 1), (-1 : ℚ) ^ r.val *
          α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (em1Adj (KZ1.δ r.succ (em1OfAdj (m + 1) (Fin.cons b w))))))) := fun k => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg_one, neg_one_mul, neg_neg]
      rw [kz1_δ_zero, h1_eq (m + 2), kz1_δ_one, show (1 : ℤ) + k = k + 1 by omega]
      have h2 : KZ1.δ ((0 : Fin (m + 2)).succ.succ) (em1OfAdj (m + 3) (Fin.cons 1 (Fin.cons k (Fin.cons b w)))) =
          em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons (k + b) w)) := by
        rw [kz1_δ_succ_succ 0 1 (Fin.cons k (Fin.cons b w)), h1_eq (m + 1), kz1_δ_one, em1Adj_ofAdj]
      have h3 : ∀ r : Fin (m + 1), KZ1.δ r.succ.succ.succ (em1OfAdj (m + 3) (Fin.cons 1 (Fin.cons k (Fin.cons b w)))) =
          em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (em1Adj (KZ1.δ r.succ (em1OfAdj (m + 1) (Fin.cons b w)))))) := fun r => by
        rw [kz1_δ_succ_succ r.succ 1 (Fin.cons k (Fin.cons b w)), kz1_δ_succ_succ r k (Fin.cons b w), em1Adj_ofAdj]
      rw [h2]; simp_rw [h3, neg_mul]; rw [Finset.sum_neg_distrib]; ring
    simp_rw [hterm]; rw [intSum_sub, intSum_add, intSum_finset_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ => intSum_smul _ _ _
  have hshift := intSum_shift a b (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k w))))
  have htel : intSum a (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons k (Fin.cons b w))) - α.1 (em1OfAdj (m + 2) (Fin.cons (k + 1) (Fin.cons b w)))) =
      -(α.1 (em1OfAdj (m + 2) (Fin.cons a (Fin.cons b w))) - α.1 (em1OfAdj (m + 2) (Fin.cons 0 (Fin.cons b w)))) := by
    have ht := intSum_telescope a (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons k (Fin.cons b w))))
    rw [← ht, ← neg_one_mul, ← intSum_smul]; congr 1; funext k; ring
  have hdeg0 : α.1 (em1OfAdj (m + 2) (Fin.cons 0 (Fin.cons b w))) = 0 :=
    α.2 _ ((em1_mem_degenerate_iff _).mpr ⟨0, by rw [em1Adj_ofAdj]; rfl⟩)
  change (ratNormCoboundary KZ1 (m + 1) (ratKz1Homotopy m α)).1 σ + (ratKz1Homotopy (m + 1) (ratNormCoboundary KZ1 (m + 2) α)).1 σ = -α.1 σ
  rw [hL, hR, htel, hdeg0, sub_zero, ← hσ]; linarith

/-! ### 3. Normalized Rational Cohomology of `K(ℤ, 1)` in All Degrees -/

/-- `H_N^0(K(ℤ, 1); ℚ) ≃ₗ[ℚ] ℚ` via evaluation at the unique `0`-simplex `0`. -/
def em_Z_one_ratNormCohomology_zero : RatNormCohomology KZ1 0 ≃ₗ[ℚ] ℚ :=
  let v0 : KZ1 _⦋0⦌ := em1OfAdj 0 Fin.elim0
  have hv0 : ∀ x : KZ1 _⦋0⦌, x = v0 := fun x => (em1Equiv 0).injective (funext fun i => i.elim0)
  let ev : RatNormCohomology KZ1 0 →ₗ[ℚ] ℚ :=
    Submodule.liftQ (ratNormCoboundaries KZ1 0)
      { toFun := fun α => α.1.1 v0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun _ h => by rw [ratNormCoboundaries, Submodule.mem_bot] at h; simp [h])
  LinearEquiv.ofBijective ev
    ⟨fun x y h => Quotient.inductionOn' x (fun α => Quotient.inductionOn' y fun β h => congrArg (ratNormCohomologyMk KZ1 0)
        (Subtype.ext <| Subtype.ext <| funext fun s => by rw [hv0 s]; exact h)) h,
     fun c => ⟨ratNormCohomologyMk KZ1 0 ⟨⟨fun _ => c, fun _ hdeg => by rcases hdeg with ⟨m, hm, _⟩; omega⟩,
       Subtype.ext <| funext fun s => by
         change ∑ i : Fin 2, (-1 : ℚ) ^ i.val * c = 0; rw [Fin.sum_univ_two]; norm_num⟩, rfl⟩⟩

/-- Canonical generator `x₁ ∈ H_N^1(K(ℤ, 1); ℚ)` sending an edge `[a]` to `(a : ℚ)`. -/
def kz1RatGen : RatNormCohomology KZ1 1 :=
  ratNormCohomologyMk KZ1 1
    ⟨⟨fun σ => (em1Adj σ 0 : ℚ), fun σ hσ => by
        rcases (em1_mem_degenerate_iff σ).mp hσ with ⟨r, hr⟩
        have hr0 : r = 0 := Fin.ext (by omega); subst hr0; simp [hr]⟩,
     Subtype.ext <| funext fun σ => by
      let a := em1Adj σ 0; let b := em1Adj σ 1
      have hσ : σ = em1OfAdj 2 (Fin.cons a (Fin.cons b Fin.elim0)) :=
        (em1Equiv 2).injective <| funext fun i => by
          change em1Adj σ i = em1Adj (em1OfAdj 2 _) i; rw [em1Adj_ofAdj]
          refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
      change ∑ i : Fin 3, (-1 : ℚ) ^ i.val * (em1Adj (KZ1.δ i σ) 0 : ℚ) = 0
      rw [hσ, Fin.sum_univ_three, kz1_δ_zero, kz1_δ_one,
        show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl, kz1_δ_succ_succ 0 a (Fin.cons b Fin.elim0)]
      simp only [em1Adj_ofAdj, Fin.cons_zero, Fin.val_zero, Fin.val_one, show ((0 : Fin 1).succ.succ : Fin 3).val = 2 from rfl]; push_cast; ring⟩

/-- `H_N^1(K(ℤ, 1); ℚ) ≃ₗ[ℚ] ℚ` via evaluation at the edge `[1]`. -/
def em_Z_one_ratNormCohomology_one : RatNormCohomology KZ1 1 ≃ₗ[ℚ] ℚ :=
  have hv0 : ∀ x y : KZ1 _⦋0⦌, x = y := fun x y => (em1Equiv 0).injective (funext fun i => i.elim0)
  have hd0 : ∀ β : RatNormCochain KZ1 0, ratNormCoboundary KZ1 0 β = 0 := fun β =>
    Subtype.ext <| funext fun s => by
      change ∑ i : Fin 2, (-1 : ℚ) ^ i.val * β.1 (KZ1.δ i s) = 0
      rw [Fin.sum_univ_two, hv0 (KZ1.δ 0 s) (KZ1.δ 1 s)]; norm_num
  let ev : RatNormCohomology KZ1 1 →ₗ[ℚ] ℚ :=
    Submodule.liftQ (ratNormCoboundaries KZ1 1)
      { toFun := fun α => α.1.1 (em1OfAdj 1 (fun _ => 1)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun α h => by
        rcases h with ⟨β, hβ⟩
        have hα0 : α.1 = 0 := (congrArg Subtype.val hβ).symm.trans (hd0 β)
        change α.1.1 _ = 0; rw [hα0]; rfl)
  LinearEquiv.ofBijective ev
    ⟨fun x y h => Quotient.inductionOn' x (fun α => Quotient.inductionOn' y fun β h => by
        have hlin : ∀ (γ : ratNormCocycles KZ1 1) (a : ℤ), γ.1.1 (em1OfAdj 1 (fun _ => a)) = (a : ℚ) * γ.1.1 (em1OfAdj 1 (fun _ => 1)) := fun γ => by
          have hadd : ∀ a b : ℤ, γ.1.1 (em1OfAdj 1 (fun _ => a + b)) = γ.1.1 (em1OfAdj 1 (fun _ => a)) + γ.1.1 (em1OfAdj 1 (fun _ => b)) := fun a b => by
            have hc := congrFun (congrArg Subtype.val γ.2) (em1OfAdj 2 (Fin.cons a (Fin.cons b Fin.elim0)))
            change ∑ i : Fin 3, (-1 : ℚ) ^ i.val * γ.1.1 (KZ1.δ i (em1OfAdj 2 (Fin.cons a (Fin.cons b Fin.elim0)))) = 0 at hc
            rw [Fin.sum_univ_three, kz1_δ_zero, kz1_δ_one,
              show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl, kz1_δ_succ_succ 0 a (Fin.cons b Fin.elim0)] at hc
            have h1a : em1OfAdj 1 (Fin.cons a (em1Adj (KZ1.δ (0 : Fin 1).succ (em1OfAdj 1 (Fin.cons b Fin.elim0))))) = em1OfAdj 1 (fun _ => a) :=
              congrArg (em1OfAdj 1) (funext fun i => by fin_cases i; rfl)
            have h1b : em1OfAdj 1 (Fin.cons b Fin.elim0) = em1OfAdj 1 (fun _ => b) :=
              congrArg (em1OfAdj 1) (funext fun i => by fin_cases i; rfl)
            have h1ab : em1OfAdj 1 (Fin.cons (a + b) Fin.elim0) = em1OfAdj 1 (fun _ => a + b) :=
              congrArg (em1OfAdj 1) (funext fun i => by fin_cases i; rfl)
            rw [h1a, h1b, h1ab] at hc; simp only [Fin.val_zero, Fin.val_one, show ((0 : Fin 1).succ.succ : Fin 3).val = 2 from rfl] at hc; linarith
          have h0 : γ.1.1 (em1OfAdj 1 (fun _ => 0)) = 0 := γ.1.2 _ ((em1_mem_degenerate_iff _).mpr ⟨0, by rw [em1Adj_ofAdj]⟩)
          have hnat : ∀ n : ℕ, γ.1.1 (em1OfAdj 1 (fun _ => (n : ℤ))) = (n : ℚ) * γ.1.1 (em1OfAdj 1 (fun _ => 1)) := fun n => by
            induction n with
            | zero => simp [h0]
            | succ n ih => rw [Nat.cast_succ, hadd, ih, Nat.cast_succ]; ring
          intro a; rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
          · exact hnat n
          · have hneg := hadd (-(n : ℤ)) (n : ℤ); rw [neg_add_cancel, h0, hnat n] at hneg; push_cast; linarith
        refine congrArg (ratNormCohomologyMk KZ1 1) (Subtype.ext <| Subtype.ext <| funext fun s => ?_)
        have hs : s = em1OfAdj 1 (fun _ => em1Adj s 0) :=
          (em1Equiv 1).injective <| funext fun i => by fin_cases i; exact (congrFun (em1Adj_ofAdj _) 0).symm
        rw [hs, hlin α, hlin β]; exact congrArg _ h) h,
     fun c => ⟨c • kz1RatGen, by
        rw [map_smul]; change c * (em1Adj (em1OfAdj 1 (fun _ => 1)) 0 : ℚ) = c; rw [em1Adj_ofAdj]; simp⟩⟩

/-- `H_N^{m+2}(K(ℤ, 1); ℚ) = 0` for all `m : ℕ`. -/
theorem em_Z_one_ratNormCohomology_vanish (m : ℕ) : Subsingleton (RatNormCohomology KZ1 (m + 2)) :=
  ⟨fun x y => Quotient.inductionOn' x (fun α => Quotient.inductionOn' y fun β => by
    have h0 : ∀ γ : ratNormCocycles KZ1 (m + 2), ratNormCohomologyMk KZ1 (m + 2) γ = 0 := fun γ => by
      change Submodule.Quotient.mk γ = 0; rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨-ratKz1Homotopy m γ.1, Subtype.ext <| Subtype.ext ?_⟩
      have hspec := ratKz1Homotopy_spec m γ.1
      rw [show ratNormCoboundary KZ1 (m + 2) γ.1 = 0 from γ.2] at hspec
      have hz : (ratKz1Homotopy (m + 1) 0).1 = 0 := funext fun _ => intSum_eq_zero_of_eq _ fun _ => rfl
      rw [hz, add_zero] at hspec
      change (ratNormCoboundary KZ1 (m + 1) (-ratKz1Homotopy m γ.1)).1 = γ.1.1
      rw [map_neg]; exact (congrArg Neg.neg hspec).trans (neg_neg _)
    exact (h0 α).trans (h0 β).symm)⟩

/-- Non-vacuous sanity check: `kz1RatGen` maps to `1` under `em_Z_one_ratNormCohomology_one` and
`H_N^2(K(ℤ, 1); ℚ) = 0`. -/
theorem rationalKZ1_sanity :
    em_Z_one_ratNormCohomology_one kz1RatGen = 1 ∧ Subsingleton (RatNormCohomology (simplicialEM ℤ 1) 2) :=
  ⟨by change (em1Adj (em1OfAdj 1 (fun _ => 1)) 0 : ℚ) = 1; rw [em1Adj_ofAdj]; simp,
   em_Z_one_ratNormCohomology_vanish 0⟩

end SymmetryPhysics.Topology.GeometricBordism.RationalKZ
