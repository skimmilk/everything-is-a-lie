/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialIntHomologyBase
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLane

/-!
# Integral Homology of `K(ℤ, 1)` via Signed Normalized Bar Contracting Homotopy

Proves `em_Z_one_intHomology_fg`: every integral homology group `H_q(K(ℤ, 1); ℤ)` is finitely
generated as a `ℤ`-module (`H_0` has a single `0`-simplex, `H_1` is cyclic on the generator `[1]`,
and `H_{m + 2} = 0` via an explicit signed bar contracting homotopy on normalized integral chains).
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SSet
open scoped BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

namespace SymmetryPhysics.Topology.GeometricBordism.KZ1IntegralHomology

private abbrev KZ1 : SSet.{0} := simplicialEM ℤ 1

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
  have h0 : (Δ[q] : SSet.{0}).δ 0 (tripleSimp q a b c hab hbc) = pairSimp q b c hbc :=
    SSet.stdSimplex.ext _ _ fun x => by fin_cases x <;> rfl
  have h1 : (Δ[q] : SSet.{0}).δ 1 (tripleSimp q a b c hab hbc) = pairSimp q a c (le_trans hab hbc) :=
    SSet.stdSimplex.ext _ _ fun x => by fin_cases x <;> rfl
  have h2 : (Δ[q] : SSet.{0}).δ 2 (tripleSimp q a b c hab hbc) = pairSimp q a b hab :=
    SSet.stdSimplex.ext _ _ fun x => by fin_cases x <;> rfl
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
    em1Adj (KZ1.δ i α) j =
      prefixSum (em1Adj α) (i.succAbove j.succ) - prefixSum (em1Adj α) (i.succAbove j.castSucc) := by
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
  change em1Adj (KZ1.δ 1 (em1OfAdj (q + 2) (Fin.cons x (Fin.cons y v)))) j =
    em1Adj (em1OfAdj (q + 1) (Fin.cons (x + y) v)) j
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

private lemma em1_mem_degenerate_of_zero {q : ℕ} (α : KZ1 _⦋q + 1⦌) (r : Fin (q + 1)) (hr : em1Adj α r = 0) :
    α ∈ KZ1.degenerate (q + 1) := by
  let v' : Fin q → ℤ := fun j => if j.1 < r.1 then em1Adj α j.castSucc else em1Adj α j.succ
  refine ⟨q, Nat.lt_succ_self q, SimplexCategory.σ r, em1OfAdj q v', ?_⟩
  apply (em1Equiv (q + 1)).injective; funext i
  change prefixSum v' (Fin.predAbove r i.succ) - prefixSum v' (Fin.predAbove r i.castSucc) = em1Adj α i
  have hpa : ∀ x : Fin (q + 2), (Fin.predAbove r x).1 = if x.1 ≤ r.1 then x.1 else x.1 - 1 := fun x => by
    by_cases hx : x.1 ≤ r.1
    · rw [if_pos hx, Fin.predAbove_of_le_castSucc r x (Fin.le_iff_val_le_val.mpr hx)]; rfl
    · rw [if_neg hx, Fin.predAbove_of_castSucc_lt r x (Fin.lt_def.mpr (by change r.1 < x.1; omega))]; rfl
  by_cases hlt : i.1 < r.1
  · have h0 : Fin.predAbove r i.castSucc = (⟨i.1, by omega⟩ : Fin q).castSucc :=
      Fin.ext (by rw [hpa, if_pos (by simp; omega)]; rfl)
    have h1 : Fin.predAbove r i.succ = (⟨i.1, by omega⟩ : Fin q).succ :=
      Fin.ext (by rw [hpa, if_pos (by simp; omega)]; rfl)
    rw [h0, h1, prefixSum_succ]; dsimp only [v']; rw [if_pos hlt]
    have : (⟨i.1, by omega⟩ : Fin q).castSucc = i := Fin.ext rfl; rw [this]; omega
  · by_cases heq : i.1 = r.1
    · have h01 : Fin.predAbove r i.succ = Fin.predAbove r i.castSucc :=
        Fin.ext (by rw [hpa, hpa, if_neg (by simp; omega), if_pos (by simp; omega)]; simp)
      rw [h01, sub_self, show i = r from Fin.ext heq, hr]
    · have h0 : Fin.predAbove r i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin q).castSucc :=
        Fin.ext (by rw [hpa, if_neg (by simp; omega)]; rfl)
      have h1 : Fin.predAbove r i.succ = (⟨i.1 - 1, by omega⟩ : Fin q).succ :=
        Fin.ext (by rw [hpa, if_neg (by simp; omega)]; simp; omega)
      rw [h0, h1, prefixSum_succ]; dsimp only [v']; rw [if_neg (by omega)]
      have : (⟨i.1 - 1, by omega⟩ : Fin q).succ = i := Fin.ext (by simp; omega); rw [this]; omega

private def signedSum {M : Type*} [AddCommGroup M] (a : ℤ) (f : ℤ → M) : M :=
  if 0 ≤ a then ∑ k ∈ Finset.Ico 0 a, f k else - ∑ k ∈ Finset.Ico a 0, f k

private lemma signedSum_zero {M : Type*} [AddCommGroup M] (f : ℤ → M) : signedSum 0 f = 0 := by
  simp [signedSum]

private lemma signedSum_add_one {M : Type*} [AddCommGroup M] (a : ℤ) (f : ℤ → M) :
    signedSum (a + 1) f = signedSum a f + f a := by
  unfold signedSum
  by_cases ha : 0 ≤ a
  · rw [if_pos (by omega), if_pos ha]
    have h : Finset.Ico (0 : ℤ) (a + 1) = insert a (Finset.Ico 0 a) := by ext x; simp; omega
    rw [h, Finset.sum_insert (by simp), add_comm]
  · by_cases ha1 : 0 ≤ a + 1
    · have haeq : a = -1 := by omega
      subst haeq; rw [if_pos (by omega), if_neg (by omega)]
      have h : Finset.Ico (-1 : ℤ) 0 = {-1} := by ext x; simp; omega
      rw [h]; simp
    · rw [if_neg ha1, if_neg ha]
      have h : Finset.Ico a (0 : ℤ) = insert a (Finset.Ico (a + 1) 0) := by ext x; simp; omega
      rw [h, Finset.sum_insert (by simp)]; abel

private lemma signedSum_shift {M : Type*} [AddCommGroup M] (a b : ℤ) (f : ℤ → M) :
    signedSum (a + b) f - signedSum b f = signedSum a (fun k => f (k + b)) := by
  induction a using Int.induction_on with
  | zero => simp [signedSum_zero]
  | succ n ih =>
    rw [show (n : ℤ) + 1 + b = (n + b) + 1 by omega, signedSum_add_one, signedSum_add_one, ← ih]; abel
  | pred n ih =>
    have h1 := signedSum_add_one (-(n : ℤ) - 1 + b) f
    have h2 := signedSum_add_one (-(n : ℤ) - 1) (fun k => f (k + b))
    rw [show -(n : ℤ) - 1 + b + 1 = -(n : ℤ) + b by omega] at h1
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at h2
    have h3 : signedSum (-(n : ℤ) + b) f - signedSum b f = signedSum (-(n : ℤ)) (fun k => f (k + b)) := ih
    rw [h1, h2] at h3
    have h4 : (signedSum (-(n : ℤ) - 1 + b) f - signedSum b f) + f (-(n : ℤ) - 1 + b) =
        signedSum (-(n : ℤ) - 1) (fun k => f (k + b)) + f (-(n : ℤ) - 1 + b) := by
      rw [← h3]; abel
    exact add_right_cancel h4

private lemma signedSum_telescope {M : Type*} [AddCommGroup M] (a : ℤ) (f : ℤ → M) :
    signedSum a (fun k => f (k + 1) - f k) = f a - f 0 := by
  induction a using Int.induction_on with
  | zero => simp [signedSum_zero]
  | succ n ih => rw [signedSum_add_one, ih]; abel
  | pred n ih =>
    have h := signedSum_add_one (-(n : ℤ) - 1) (fun k => f (k + 1) - f k)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega, ih] at h
    have := eq_sub_of_add_eq h.symm; rw [this]; abel

private lemma signedSum_const {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    signedSum a (fun _ => x) = a • x := by
  induction a using Int.induction_on with
  | zero => simp [signedSum_zero]
  | succ n ih => rw [signedSum_add_one, ih, add_zsmul, one_zsmul]
  | pred n ih =>
    have h := signedSum_add_one (-(n : ℤ) - 1) (fun _ => x)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega, ih] at h
    have := eq_sub_of_add_eq h.symm; rw [this, sub_zsmul, one_zsmul, sub_eq_add_neg]

private lemma signedSum_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →ₗ[ℤ] N)
    (a : ℤ) (f : ℤ → M) : φ (signedSum a f) = signedSum a (fun k => φ (f k)) := by
  unfold signedSum; split_ifs <;> simp [map_sum]

private def normSingle (S : SSet.{0}) {n : ℕ} (σ : S _⦋n⦌) : IntNormChain S n :=
  if h : σ ∈ S.nonDegenerate n then Finsupp.single ⟨σ, h⟩ 1 else 0

private lemma normSingle_eq_zero_of_degenerate (S : SSet.{0}) {n : ℕ} {σ : S _⦋n⦌}
    (hσ : σ ∈ S.degenerate n) : normSingle S σ = 0 :=
  dif_neg (by rwa [← S.mem_degenerate_iff_notMem_nonDegenerate])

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
          have hlt : (φ.toOrderHom r.castSucc).1 < (φ.toOrderHom r.succ).1 :=
            lt_of_le_of_ne hle (fun h => hall r (Fin.ext h))
          simp only [Fin.val_succ, Fin.val_castSucc] at hlt ih ⊢; omega
      have hlast := hmono (Fin.last (q + 1))
      have hlt := (φ.toOrderHom (Fin.last (q + 1))).2
      rw [Fin.val_last] at hlast; change _ < m + 1 at hlt; omega
    rcases hex with ⟨r, hr⟩; refine ⟨r, ?_⟩
    rw [← hτ]; change τ.1 ((SSet.stdSimplex.map φ).app (op ⦋1⦌) (edgeSimp (q + 1) r)) = 0
    rw [em1_apply_eq_prefixSum]
    have h01 : ((SSet.stdSimplex.map φ).app (op ⦋1⦌) (edgeSimp (q + 1) r)) 0 =
        ((SSet.stdSimplex.map φ).app (op ⦋1⦌) (edgeSimp (q + 1) r)) 1 := hr
    rw [h01, sub_self]
  · rintro ⟨r, hr⟩; exact em1_mem_degenerate_of_zero α r hr

private lemma normSingle_eq_zero_of_zero_adj {q : ℕ} (v : Fin (q + 1) → ℤ) (r : Fin (q + 1)) (hr : v r = 0) :
    normSingle KZ1 (em1OfAdj (q + 1) v) = 0 :=
  normSingle_eq_zero_of_degenerate KZ1 (em1_mem_degenerate_of_zero _ r (by rw [em1Adj_ofAdj]; exact hr))

private lemma intNormBoundary_normSingle_of_nd (S : SSet.{0}) (n : ℕ) (σ : S _⦋n + 1⦌)
    (hσ : σ ∈ S.nonDegenerate (n + 1)) :
    intNormBoundary S n (normSingle S σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • normSingle S (S.δ i σ) := by
  simp only [normSingle, dif_pos hσ, intNormBoundary_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S.δ i σ ∈ S.nonDegenerate n
  · rw [dif_pos h, dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [dif_neg h, dif_neg h, smul_zero]

private lemma kz1_bar_boundary {k : ℕ} (r : ℤ) (v : Fin k → ℤ) (hv : ∀ j, v j ≠ 0) :
    intNormBoundary KZ1 (k + 1) (normSingle KZ1 (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons r v)))) =
      ∑ i : Fin (k + 3), (-1 : ℤ) ^ i.val • normSingle KZ1 (KZ1.δ i (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons r v)))) := by
  by_cases hr : r = 0
  · subst hr
    rw [normSingle_eq_zero_of_zero_adj _ 1 (by simp), map_zero]; symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : normSingle KZ1 (KZ1.δ 0 (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons 0 v)))) = 0 := by
      rw [kz1_δ_zero]; exact normSingle_eq_zero_of_zero_adj _ 0 rfl
    have h1 : KZ1.δ 1 (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons 0 v))) = em1OfAdj (k + 1) (Fin.cons 1 v) := by
      rw [kz1_δ_one, add_zero]
    have h2 : KZ1.δ 2 (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons 0 v))) = em1OfAdj (k + 1) (Fin.cons 1 v) := by
      cases k with
      | zero =>
        rw [show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl, kz1_δ_succ_succ]
        congr 1; funext j; rw [Fin.eq_zero j]; rfl
      | succ k' =>
        let b := v 0; let w : Fin k' → ℤ := fun j => v j.succ
        have hv' : v = Fin.cons b w := funext fun j => Fin.cases rfl (fun _ => rfl) j
        rw [hv', show (2 : Fin (k' + 4)) = (0 : Fin (k' + 2)).succ.succ from rfl, kz1_δ_succ_succ,
          show (0 : Fin (k' + 2)).succ = 1 from rfl, kz1_δ_one, zero_add, em1Adj_ofAdj]
    have htail : ∀ j : Fin k, normSingle KZ1 (KZ1.δ j.succ.succ.succ (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons 0 v)))) = 0 := fun j => by
      cases k with
      | zero => exact j.elim0
      | succ k' =>
        rw [kz1_δ_succ_succ j.succ, kz1_δ_succ_succ j, em1Adj_ofAdj]
        exact normSingle_eq_zero_of_zero_adj _ 1 (by simp)
    have hsum0 : ∑ x : Fin k, (-1 : ℤ) ^ (x.succ.succ.succ : ℕ) •
        normSingle KZ1 (KZ1.δ x.succ.succ.succ (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons 0 v)))) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [htail x, smul_zero]
    rw [h0, smul_zero, zero_add, hsum0, add_zero]
    have h1' : (0 : Fin (k + 2)).succ = (1 : Fin (k + 3)) := rfl
    have h2' : (0 : Fin (k + 1)).succ.succ = (2 : Fin (k + 3)) := rfl
    rw [h1', h2', h1, h2]
    simp only [Fin.val_one, Fin.val_two, pow_one, neg_one_smul, show (-1 : ℤ) ^ 2 = 1 by decide, one_smul, neg_add_cancel]
  · refine intNormBoundary_normSingle_of_nd KZ1 (k + 1) _ ?_
    by_contra hnot
    rcases (em1_mem_degenerate_iff _).mp ((KZ1.mem_degenerate_iff_notMem_nonDegenerate _).mpr hnot) with ⟨j, hj⟩
    rw [em1Adj_ofAdj] at hj
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j hj
    · norm_num
    · exact hr
    · exact hv j''

private def kz1BarHomotopy (k : ℕ) : IntNormChain KZ1 (k + 1) →ₗ[ℤ] IntNormChain KZ1 (k + 2) :=
  Finsupp.lsum ℤ fun σ => LinearMap.toSpanSingleton ℤ _
    (- signedSum (em1Adj σ.1 0) fun r => normSingle KZ1 (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons r (fun j => em1Adj σ.1 j.succ)))))

private lemma kz1BarHomotopy_normSingle (k : ℕ) (σ : KZ1 _⦋k + 1⦌) :
    kz1BarHomotopy k (normSingle KZ1 σ) =
      - signedSum (em1Adj σ 0) fun r => normSingle KZ1 (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons r (fun j => em1Adj σ j.succ)))) := by
  by_cases hσ : σ ∈ KZ1.nonDegenerate (k + 1)
  · simp [normSingle, dif_pos hσ, kz1BarHomotopy, Finsupp.lsum_apply]
  · rw [normSingle_eq_zero_of_degenerate KZ1 ((KZ1.mem_degenerate_iff_notMem_nonDegenerate σ).mpr hσ), map_zero]
    rcases (em1_mem_degenerate_iff σ).mp ((KZ1.mem_degenerate_iff_notMem_nonDegenerate σ).mpr hσ) with ⟨j, hj⟩
    refine Fin.cases (fun hj0 => ?_) (fun j' hj' => ?_) j hj
    · rw [hj0, signedSum_zero, neg_zero]
    · symm; rw [neg_eq_zero]
      have hall : ∀ r : ℤ, normSingle KZ1 (em1OfAdj (k + 2) (Fin.cons 1 (Fin.cons r (fun j => em1Adj σ j.succ)))) = 0 := fun r =>
        normSingle_eq_zero_of_zero_adj _ j'.succ.succ (by simp [hj'])
      simp_rw [hall, signedSum_const, smul_zero]

private lemma kz1BarHomotopy_spec (m : ℕ) (σ : KZ1.nonDegenerate (m + 2)) :
    intNormBoundary KZ1 (m + 2) (kz1BarHomotopy (m + 1) (Finsupp.single σ 1)) +
      kz1BarHomotopy m (intNormBoundary KZ1 (m + 1) (Finsupp.single σ 1)) = Finsupp.single σ 1 := by
  let a : ℤ := em1Adj σ.1 0; let b : ℤ := em1Adj σ.1 1; let w : Fin m → ℤ := fun j => em1Adj σ.1 j.succ.succ
  have hnd : ∀ j : Fin (m + 2), em1Adj σ.1 j ≠ 0 := fun j hj =>
    (KZ1.mem_degenerate_iff_notMem_nonDegenerate σ.1).mp (em1_mem_degenerate_of_zero σ.1 j hj) σ.2
  have hσ_eq : σ.1 = em1OfAdj (m + 2) (Fin.cons a (Fin.cons b w)) :=
    (em1Equiv (m + 2)).injective <| funext fun x => by
      change em1Adj σ.1 x = em1Adj (em1OfAdj (m + 2) (Fin.cons a (Fin.cons b w))) x
      rw [em1Adj_ofAdj]; exact Fin.cases rfl (fun y => Fin.cases rfl (fun _ => rfl) y) x
  have hbw : (fun j : Fin (m + 1) => em1Adj σ.1 j.succ) = Fin.cons b w :=
    funext fun j => Fin.cases rfl (fun _ => rfl) j
  have hhv : ∀ j : Fin (m + 1), (Fin.cons b w : Fin (m + 1) → ℤ) j ≠ 0 := fun j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact hnd 1
    · exact hnd j'.succ.succ
  have hL : intNormBoundary KZ1 (m + 2) (kz1BarHomotopy (m + 1) (Finsupp.single σ 1)) =
      Finsupp.single σ 1 -
      signedSum a (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons (r + b) w)))) +
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 • signedSum a (fun r =>
        normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r (em1Adj (KZ1.δ j.succ (em1OfAdj (m + 1) (Fin.cons b w)))))))) := by
    have h1 : Finsupp.single σ (1 : ℤ) = normSingle KZ1 σ.1 := by simp [normSingle, σ.2]
    rw [h1, kz1BarHomotopy_normSingle, map_neg, signedSum_map, hbw]
    have hinner : ∀ r : ℤ,
        intNormBoundary KZ1 (m + 2) (normSingle KZ1 (em1OfAdj (m + 3) (Fin.cons 1 (Fin.cons r (Fin.cons b w))))) =
          (normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons r (Fin.cons b w))) -
           normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons (r + 1) (Fin.cons b w)))) +
          normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons (r + b) w))) -
          ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 •
            normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r (em1Adj (KZ1.δ j.succ (em1OfAdj (m + 1) (Fin.cons b w))))))) := fun r => by
      rw [kz1_bar_boundary r (Fin.cons b w) hhv, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, neg_mul, one_mul, neg_one_smul, neg_neg]
      rw [kz1_δ_zero, show (0 : Fin (m + 3)).succ = 1 from rfl, kz1_δ_one, add_comm (1 : ℤ) r,
        show (0 : Fin (m + 2)).succ.succ = (0 : Fin (m + 2)).succ.succ from rfl, kz1_δ_succ_succ (0 : Fin (m + 2)),
        show (0 : Fin (m + 2)).succ = 1 from rfl, kz1_δ_one, em1Adj_ofAdj]
      have htail : ∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 * -1 * -1 * -1) •
          normSingle KZ1 (KZ1.δ j.succ.succ.succ (em1OfAdj (m + 3) (Fin.cons 1 (Fin.cons r (Fin.cons b w))))) =
          - ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 •
            normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r (em1Adj (KZ1.δ j.succ (em1OfAdj (m + 1) (Fin.cons b w))))))) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [kz1_δ_succ_succ j.succ, kz1_δ_succ_succ j, em1Adj_ofAdj]; simp [neg_smul]
      rw [htail]; abel
    simp_rw [hinner]
    have hsplit : ∀ (f₁ f₂ f₃ : ℤ → IntNormChain KZ1 (m + 2)),
        - signedSum a (fun r => f₁ r + f₂ r - f₃ r) =
          (- signedSum a f₁) - signedSum a f₂ + signedSum a f₃ := fun f₁ f₂ f₃ => by
      unfold signedSum; split_ifs <;> simp [Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> abel
    rw [hsplit]
    have htel : - signedSum a (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons r (Fin.cons b w))) -
          normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons (r + 1) (Fin.cons b w)))) = normSingle KZ1 σ.1 := by
      have hneg : - signedSum a (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons r (Fin.cons b w))) -
            normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons (r + 1) (Fin.cons b w)))) =
          signedSum a (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons (r + 1) (Fin.cons b w))) -
            normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons r (Fin.cons b w)))) := by
        unfold signedSum; split_ifs <;> simp
      rw [hneg, signedSum_telescope a (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons r (Fin.cons b w)))),
        normSingle_eq_zero_of_zero_adj (Fin.cons 0 (Fin.cons b w)) 0 rfl, sub_zero, ← hσ_eq]
    have hcomm : signedSum a (fun r => ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 •
          normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r (em1Adj (KZ1.δ j.succ (em1OfAdj (m + 1) (Fin.cons b w)))))))) =
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 • signedSum a (fun r =>
          normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r (em1Adj (KZ1.δ j.succ (em1OfAdj (m + 1) (Fin.cons b w)))))))) := by
      unfold signedSum; split_ifs
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.smul_sum).symm
      · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_neg, Finset.smul_sum]
    rw [htel, hcomm, ← h1]
  have hR : kz1BarHomotopy m (intNormBoundary KZ1 (m + 1) (Finsupp.single σ 1)) =
      - signedSum b (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r w)))) +
      signedSum (a + b) (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r w)))) -
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 • signedSum a (fun r =>
        normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r (em1Adj (KZ1.δ j.succ (em1OfAdj (m + 1) (Fin.cons b w)))))))) := by
    have h1 : Finsupp.single σ (1 : ℤ) = normSingle KZ1 σ.1 := by simp [normSingle, σ.2]
    rw [h1, intNormBoundary_normSingle_of_nd KZ1 (m + 1) σ.1 σ.2, map_sum, hσ_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [map_zsmul, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, one_mul, neg_one_smul]
    rw [kz1_δ_zero, show (0 : Fin (m + 2)).succ = 1 from rfl, kz1_δ_one,
      map_neg, kz1BarHomotopy_normSingle, kz1BarHomotopy_normSingle]
    have hval : ∀ (x : ℤ) (v : Fin m → ℤ),
        signedSum (em1Adj (em1OfAdj (m + 1) (Fin.cons x v)) 0)
          (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r (fun j => em1Adj (em1OfAdj (m + 1) (Fin.cons x v)) j.succ))))) =
        signedSum x (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r v)))) := fun x v => by
      simp only [em1Adj_ofAdj, Fin.cons_zero, Fin.cons_succ]
    rw [hval, hval, neg_neg]
    have htail : ∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 * -1 * -1) •
        kz1BarHomotopy m (normSingle KZ1 (KZ1.δ j.succ.succ (em1OfAdj (m + 2) (Fin.cons a (Fin.cons b w))))) =
        - ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 • signedSum a (fun r =>
          normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r (em1Adj (KZ1.δ j.succ (em1OfAdj (m + 1) (Fin.cons b w)))))))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [kz1_δ_succ_succ j, kz1BarHomotopy_normSingle, hval]; simp [smul_neg]
    rw [htail]; abel
  rw [hL, hR, ← signedSum_shift a b (fun r => normSingle KZ1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons r w))))]; abel

/-- Every integral homology group `H_q(K(ℤ, 1); ℤ)` is finitely generated. -/
theorem em_Z_one_intHomology_fg (q : ℕ) : Module.Finite ℤ (IntHomology (simplicialEM ℤ 1) q) := by
  match q with
  | 0 =>
    have : Finite (KZ1 _⦋0⦌) := Finite.of_equiv (Fin 0 → ℤ) (em1Equiv 0).symm
    let _ : Fintype (KZ1 _⦋0⦌) := Fintype.ofFinite _
    have : Module.Finite ℤ (IntChain KZ1 0) := Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm
    have : Module.Finite ℤ (intCycles KZ1 0) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    exact Module.Finite.of_surjective ((intBoundaries KZ1 0).mkQ) (Submodule.mkQ_surjective _)
  | 1 =>
    suffices Module.Finite ℤ ((intNormComplex KZ1).Homology 1) from
      Module.Finite.equiv (intNormHomologyEquiv KZ1 1)
    let gen : IntNormChain KZ1 1 := normSingle KZ1 (em1OfAdj 1 (fun _ => 1))
    have hgen_cyc : intNormBoundary KZ1 0 gen = 0 := by
      have hnd : em1OfAdj 1 (fun _ => 1) ∈ KZ1.nonDegenerate 1 := by
        by_contra hnot
        rcases (em1_mem_degenerate_iff _).mp ((KZ1.mem_degenerate_iff_notMem_nonDegenerate _).mpr hnot) with ⟨j, hj⟩
        rw [em1Adj_ofAdj] at hj; exact one_ne_zero hj
      rw [intNormBoundary_normSingle_of_nd KZ1 0 _ hnd, Fin.sum_univ_two]
      have h01 : KZ1.δ 0 (em1OfAdj 1 (fun _ => 1)) = KZ1.δ 1 (em1OfAdj 1 (fun _ => 1)) :=
        (em1Equiv 0).injective (funext fun j => j.elim0)
      rw [h01]; simp
    have hgen_span : ∀ σ : KZ1.nonDegenerate 1,
        Finsupp.single σ (1 : ℤ) - em1Adj σ.1 0 • gen =
          intNormBoundary KZ1 1 (kz1BarHomotopy 0 (Finsupp.single σ 1)) := fun σ => by
      have h1 : Finsupp.single σ (1 : ℤ) = normSingle KZ1 σ.1 := by simp [normSingle, σ.2]
      rw [h1, kz1BarHomotopy_normSingle, map_neg, signedSum_map]
      have hinner : ∀ r : ℤ,
          intNormBoundary KZ1 1 (normSingle KZ1 (em1OfAdj 2 (Fin.cons 1 (Fin.cons r (fun j : Fin 0 => j.elim0))))) =
            normSingle KZ1 (em1OfAdj 1 (fun _ => r)) - normSingle KZ1 (em1OfAdj 1 (fun _ => r + 1)) + gen := fun r => by
        rw [kz1_bar_boundary r Fin.elim0 (fun j => j.elim0), Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_smul,
          show (-1 : ℤ) ^ 2 = 1 by decide]
        have heq1 : ∀ x : ℤ, (Fin.cons x Fin.elim0 : Fin 1 → ℤ) = fun _ => x := fun x =>
          funext fun j => by rw [Fin.eq_zero j]; rfl
        rw [kz1_δ_zero, kz1_δ_one, add_comm (1 : ℤ) r, heq1, heq1,
          show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl, kz1_δ_succ_succ,
          show em1OfAdj 1 (Fin.cons 1 _) = em1OfAdj 1 (fun _ => 1) from
            congrArg (em1OfAdj 1) (funext fun j => by rw [Fin.eq_zero j]; rfl)]
        abel
      have h0eq : (fun j : Fin 0 => em1Adj σ.1 j.succ) = fun j : Fin 0 => j.elim0 := funext fun j => j.elim0
      rw [h0eq]; simp_rw [hinner]
      have hsplit : - signedSum (em1Adj σ.1 0) (fun r => normSingle KZ1 (em1OfAdj 1 (fun _ => r)) -
            normSingle KZ1 (em1OfAdj 1 (fun _ => r + 1)) + gen) =
          signedSum (em1Adj σ.1 0) (fun r => normSingle KZ1 (em1OfAdj 1 (fun _ => r + 1)) -
            normSingle KZ1 (em1OfAdj 1 (fun _ => r))) - signedSum (em1Adj σ.1 0) (fun _ => gen) := by
        unfold signedSum; split_ifs <;> (simp [Finset.sum_add_distrib]; try abel)
      rw [hsplit, signedSum_telescope (em1Adj σ.1 0) (fun r => normSingle KZ1 (em1OfAdj 1 (fun _ => r))),
        signedSum_const, normSingle_eq_zero_of_zero_adj (fun _ => (0 : ℤ)) 0 rfl, sub_zero]
      have hσ1 : em1OfAdj 1 (fun _ => em1Adj σ.1 0) = σ.1 :=
        (em1Equiv 1).injective (funext fun j => by
          change em1Adj (em1OfAdj 1 (fun _ => em1Adj σ.1 0)) j = em1Adj σ.1 j
          rw [em1Adj_ofAdj, Fin.eq_zero j])
      rw [hσ1]
    let aug1 : IntNormChain KZ1 1 →ₗ[ℤ] ℤ :=
      Finsupp.lsum ℤ fun σ : KZ1.nonDegenerate 1 => LinearMap.toSpanSingleton ℤ ℤ (em1Adj σ.1 0)
    have hdiff_all : ∀ w : IntNormChain KZ1 1, w - aug1 w • gen = intNormBoundary KZ1 1 (kz1BarHomotopy 0 w) := fun w =>
      Finsupp.induction_linear w (by simp)
        (fun u v hu hv => by rw [map_add, map_add, map_add, add_smul, ← hu, ← hv]; abel)
        (fun σ a => by
          have haug : aug1 (Finsupp.single σ a) = a • em1Adj σ.1 0 := by simp [aug1, Finsupp.lsum_apply]
          have hsing : Finsupp.single σ a = a • Finsupp.single σ (1 : ℤ) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [haug, hsing, map_zsmul, map_zsmul, ← hgen_span σ, smul_sub, smul_eq_mul, mul_smul])
    refine Module.finite_def.mpr ⟨{(intNormComplex KZ1).homologyMk 1 ⟨gen, hgen_cyc⟩}, eq_top_iff.mpr fun x _ => ?_⟩
    refine Quotient.inductionOn' x fun z => ?_
    have heq : (intNormComplex KZ1).homologyMk 1 z = aug1 z.1 • (intNormComplex KZ1).homologyMk 1 ⟨gen, hgen_cyc⟩ := by
      rw [← sub_eq_zero, ← map_zsmul, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨kz1BarHomotopy 0 z.1, Subtype.ext (hdiff_all z.1).symm⟩
    change (intNormComplex KZ1).homologyMk 1 z ∈ _
    rw [heq]; exact Submodule.smul_mem _ (aug1 z.1) (Submodule.subset_span (Finset.mem_singleton_self _))
  | m + 2 =>
    suffices h0 : Subsingleton ((intNormComplex KZ1).Homology (m + 2)) by
      exact Module.Finite.of_surjective (0 : ℤ →ₗ[ℤ] IntHomology KZ1 (m + 2)) fun y =>
        ⟨0, (intNormHomologyEquiv KZ1 (m + 2)).symm.injective (h0.elim _ _)⟩
    refine ⟨fun x y => Quotient.inductionOn₂' x y fun z₁ z₂ => ?_⟩
    change (intNormComplex KZ1).homologyMk (m + 2) z₁ = (intNormComplex KZ1).homologyMk (m + 2) z₂
    rw [← sub_eq_zero, ← map_sub]
    have hspec : ∀ w : IntNormChain KZ1 (m + 2),
        intNormBoundary KZ1 (m + 2) (kz1BarHomotopy (m + 1) w) + kz1BarHomotopy m (intNormBoundary KZ1 (m + 1) w) = w :=
      fun w => Finsupp.induction_linear w (by simp)
        (fun u v hu hv => by simp only [map_add]; rw [← add_assoc, add_assoc (intNormBoundary KZ1 (m + 2) _),
          add_comm (intNormBoundary KZ1 (m + 2) ((kz1BarHomotopy (m + 1)) v)), ← add_assoc, add_assoc, hu, hv])
        (fun σ a => by
          have hsing : Finsupp.single σ a = a • Finsupp.single σ (1 : ℤ) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hsing, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add, kz1BarHomotopy_spec m σ])
    have hz := hspec (z₁.1 - z₂.1)
    have hbd : intNormBoundary KZ1 (m + 1) (z₁.1 - z₂.1) = 0 := by
      rw [map_sub, show intNormBoundary KZ1 (m + 1) z₁.1 = 0 from z₁.2,
        show intNormBoundary KZ1 (m + 1) z₂.1 = 0 from z₂.2, sub_self]
    rw [hbd, map_zero, add_zero] at hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨kz1BarHomotopy (m + 1) (z₁.1 - z₂.1), Subtype.ext hz⟩


end SymmetryPhysics.Topology.GeometricBordism.KZ1IntegralHomology
