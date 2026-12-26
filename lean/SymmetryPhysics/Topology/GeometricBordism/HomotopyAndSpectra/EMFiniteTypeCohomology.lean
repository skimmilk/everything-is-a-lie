/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SerreKZ2Cohomology

/-!
# Finite-Type Mod-2 Cohomology of Eilenberg–MacLane Spaces `K(G, n)`

Proves that for every finitely generated abelian group `G` and every `n ≥ 1`, every mod-2
cohomology group `H^q(K(G, n); 𝔽₂)` is finite-dimensional over `𝔽₂`:

1. **Finite abelian groups (`em_mod2_cohomology_finite_of_finite`):** when `[Finite G]`, every
   simplex set `K(G, n)_q` is finite, so `H^q(K(G, n); 𝔽₂)` is finite for all `n, q : ℕ`.
2. **Circle base case `K(ℤ, 1)` (`em_Z_one_cohomology_subsingleton`, `em_Z_one_cohomology_finite`):**
   identifies `K(ℤ, 1)_q ≃ (Fin q → ℤ)` via adjacent edge values, proves `H^1(K(ℤ, 1); 𝔽₂)` is
   finite-dimensional via cocycle additivity, and constructs an explicit normalized cochain
   contracting homotopy proving `H^{m+2}(K(ℤ, 1); 𝔽₂) = 0` for all `m : ℕ`.
3. **Free cyclic spaces `K(ℤ, n)` (`em_Z_cohomology_finite`):** by induction on `n ≥ 1` using
   `finite_type_of_acyclic_serre` on the path-loop fibration `K(ℤ, n) → W K(ℤ, n) → K(ℤ, n+1)`.
4. **All finitely generated abelian groups (`em_mod2_cohomology_finite`):** combines
   `AddCommGroup.equiv_free_prod_directSum_zmod`, `emProdIso`, and `prod_cohomology_finite`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.SerreKZ2
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.EMFiniteType

/-! ### 1. Finite Abelian Groups -/

private lemma stdSimplex_finite (q n : ℕ) : Finite ((Δ[q] : SSet.{0}) _⦋n⦌) :=
  Finite.of_injective (fun φ : (Δ[q] : SSet.{0}) _⦋n⦌ => (fun a : Fin (n + 1) => φ a))
    (fun _ _ h => SSet.stdSimplex.ext _ _ (congrFun h))

private lemma module_finite_of_finite {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M] :
    Module.Finite (ZMod 2) M := by
  let _ : Fintype M := Fintype.ofFinite M
  exact Module.Finite.of_surjective (Finsupp.linearCombination (ZMod 2) (id : M → M))
    (fun x => ⟨Finsupp.single x 1, by simp⟩)

/-- For every finite abelian group `G` and all `n, q : ℕ`, `H^q(K(G, n); 𝔽₂)` is finite-dimensional. -/
theorem em_mod2_cohomology_finite_of_finite (G : Type) [AddCommGroup G] [Finite G] (n q : ℕ) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM G n) q) := by
  have : Finite ((Δ[q] : SSet.{0}) _⦋n⦌) := stdSimplex_finite q n
  have : Finite ((simplicialEM G n) _⦋q⦌) := Subtype.finite
  have : Finite (Mod2CapProduct.cocycles (simplicialEM G n) q) := Subtype.finite
  have : Finite (Mod2CapProduct.Cohomology (simplicialEM G n) q) :=
    Finite.of_surjective (cohomologyMk (simplicialEM G n) q) (Submodule.mkQ_surjective _)
  exact module_finite_of_finite

/-! ### 2. Adjacent-Edge Coordinates and Normalized Contracting Homotopy for `K(ℤ, 1)` -/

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
  right_inv v := funext fun i => by
    change prefixSum v i.succ - prefixSum v i.castSucc = v i; rw [prefixSum_succ]; omega

private lemma em1Adj_ofAdj {q : ℕ} (v : Fin q → ℤ) : em1Adj (em1OfAdj q v) = v :=
  (em1Equiv q).apply_symm_apply v

private lemma em1Adj_δ {q : ℕ} (i : Fin (q + 2)) (α : KZ1 _⦋q + 1⦌) (j : Fin q) :
    em1Adj (KZ1.δ i α) j =
      prefixSum (em1Adj α) (i.succAbove j.succ) - prefixSum (em1Adj α) (i.succAbove j.castSucc) := by
  change α.1 ((SSet.stdSimplex.δ i).app (op ⦋1⦌) (edgeSimp q j)) = _
  rw [em1_apply_eq_prefixSum]; rfl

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
    | zero =>
      rw [show (0 : Fin (q + 2)).succ = (0 : Fin (q + 2)).succ from rfl, prefixSum_succ]
      simp [prefixSum]
    | succ k ih =>
      rw [prefixSum_succ, prefixSum_succ, show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl, ih]
      simp; omega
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

private def intInterval (a : ℤ) : Finset ℤ := if 0 ≤ a then Finset.Ico 0 a else Finset.Ico a 0

private lemma intInterval_zero : intInterval 0 = ∅ := by simp [intInterval]

private lemma chi_intInterval (a j : ℤ) :
    (if j ∈ intInterval a then (1 : ZMod 2) else 0) =
      (if 0 ≤ j then (1 : ZMod 2) else 0) + (if a ≤ j then (1 : ZMod 2) else 0) := by
  unfold intInterval
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp only [Finset.mem_Ico] at * <;> first | omega | decide

private lemma sum_intInterval_shift (a b : ℤ) (f : ℤ → ZMod 2) :
    (∑ k ∈ intInterval (a + b), f k) + (∑ k ∈ intInterval b, f k) =
      ∑ k ∈ intInterval a, f (k + b) := by
  let S : Finset ℤ := intInterval (a + b) ∪ (intInterval b ∪ (intInterval a).image (· + b))
  have hsub1 : intInterval (a + b) ⊆ S := Finset.subset_union_left
  have hsub2 : intInterval b ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
  have hsub3 : (intInterval a).image (· + b) ⊆ S := Finset.subset_union_right.trans Finset.subset_union_right
  have hrw : ∀ T ⊆ S, ∑ k ∈ T, f k = ∑ j ∈ S, (if j ∈ T then (1 : ZMod 2) else 0) * f j := fun T hT => by
    rw [← Finset.sum_subset hT (fun j _ hj => by simp [hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  have hR : ∑ k ∈ intInterval a, f (k + b) = ∑ j ∈ (intInterval a).image (· + b), f j :=
    (Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)).symm
  rw [hrw _ hsub1, hrw _ hsub2, hR, hrw _ hsub3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul]; congr 1
  have hmem : j ∈ (intInterval a).image (· + b) ↔ j - b ∈ intInterval a :=
    ⟨fun h => by rcases Finset.mem_image.mp h with ⟨k, hk, rfl⟩; simpa using hk,
     fun h => Finset.mem_image.mpr ⟨j - b, h, sub_add_cancel j b⟩⟩
  rw [show (if j ∈ (intInterval a).image (· + b) then (1 : ZMod 2) else 0) =
      if j - b ∈ intInterval a then (1 : ZMod 2) else 0 from if_congr hmem rfl rfl]
  rw [chi_intInterval, chi_intInterval, chi_intInterval,
    if_congr (sub_nonneg : 0 ≤ j - b ↔ b ≤ j) rfl rfl,
    if_congr (le_sub_iff_add_le : a ≤ j - b ↔ a + b ≤ j) rfl rfl]
  calc ((if 0 ≤ j then (1 : ZMod 2) else 0) + (if a + b ≤ j then 1 else 0)) +
        ((if 0 ≤ j then 1 else 0) + (if b ≤ j then 1 else 0))
      = ((if 0 ≤ j then (1 : ZMod 2) else 0) + (if 0 ≤ j then 1 else 0)) +
        ((if b ≤ j then 1 else 0) + (if a + b ≤ j then 1 else 0)) := by abel
    _ = _ := by rw [zmod2_add_self, zero_add]

private lemma sum_intInterval_telescope (a : ℤ) (f : ℤ → ZMod 2) :
    ∑ k ∈ intInterval a, (f k + f (k + 1)) = f 0 + f a := by
  by_cases ha : 0 ≤ a
  · lift a to ℕ using ha; unfold intInterval; rw [if_pos (Int.natCast_nonneg a)]
    induction a with
    | zero => simp [zmod2_add_self]
    | succ n ih =>
      have hico : Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert (n : ℤ) (Finset.Ico (0 : ℤ) (n : ℤ)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]; omega
      rw [hico, Finset.sum_insert (by simp), ih]
      calc (f n + f ((n : ℤ) + 1)) + (f 0 + f n)
          = (f n + f n) + (f 0 + f ((n + 1 : ℕ) : ℤ)) := by push_cast; abel
        _ = f 0 + f ((n + 1 : ℕ) : ℤ) := by rw [zmod2_add_self, zero_add]
  · have hneg : 0 ≤ -a := by omega
    lift -a to ℕ using hneg with n hn
    have ha_eq : a = -(n : ℤ) := by omega
    subst ha_eq; unfold intInterval; rw [if_neg ha]
    suffices ∀ m : ℕ, ∑ k ∈ Finset.Ico (-(m : ℤ)) 0, (f k + f (k + 1)) = f 0 + f (-(m : ℤ)) from this n
    intro m; induction m with
    | zero => simp [zmod2_add_self]
    | succ m ih =>
      have hico : Finset.Ico (-((m + 1 : ℕ) : ℤ)) 0 = insert (-((m + 1 : ℕ) : ℤ)) (Finset.Ico (-(m : ℤ)) 0) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]; omega
      rw [hico, Finset.sum_insert (by simp [Finset.mem_Ico]),
        show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; omega, ih]
      calc (f (-((m + 1 : ℕ) : ℤ)) + f (-(m : ℤ))) + (f 0 + f (-(m : ℤ)))
          = (f (-(m : ℤ)) + f (-(m : ℤ))) + (f 0 + f (-((m + 1 : ℕ) : ℤ))) := by abel
        _ = f 0 + f (-((m + 1 : ℕ) : ℤ)) := by rw [zmod2_add_self, zero_add]

private def kz1Homotopy (m : ℕ) (α : NormCochain KZ1 (m + 2)) : NormCochain KZ1 (m + 1) :=
  ⟨fun σ => ∑ k ∈ intInterval (em1Adj σ 0),
      α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (fun j : Fin m => em1Adj σ j.succ)))),
   fun σ hσ => by
    dsimp only; rcases (em1_mem_degenerate_iff σ).mp hσ with ⟨r, hr⟩
    refine Fin.cases (fun hr0 => ?_) (fun j hrj => ?_) r hr
    · rw [hr0, intInterval_zero, Finset.sum_empty]
    · refine Finset.sum_eq_zero fun k _ => α.2 _ ((em1_mem_degenerate_iff _).mpr ⟨j.succ.succ, ?_⟩)
      rw [show em1Adj (em1OfAdj (m + 2) _) j.succ.succ = em1Adj σ j.succ from
        congrFun ((em1Equiv (m + 2)).apply_symm_apply _) j.succ.succ]; exact hrj⟩

private lemma kz1Homotopy_spec (m : ℕ) (α : NormCochain KZ1 (m + 2)) :
    (normCoboundary KZ1 (m + 1) (kz1Homotopy m α)).1 + (kz1Homotopy (m + 1) (normCoboundary KZ1 (m + 2) α)).1 = α.1 := by
  funext σ
  let a : ℤ := em1Adj σ 0; let b : ℤ := em1Adj σ 1; let w : Fin m → ℤ := fun j => em1Adj σ j.succ.succ
  have hσ : σ = em1OfAdj (m + 2) (Fin.cons a (Fin.cons b w)) :=
    (em1Equiv (m + 2)).injective <| funext fun x => by
      change em1Adj σ x = em1Adj (em1OfAdj (m + 2) (Fin.cons a (Fin.cons b w))) x
      rw [em1Adj_ofAdj]; refine Fin.cases rfl (fun y => Fin.cases rfl (fun _ => rfl) y) x
  have hval : ∀ (x : ℤ) (v : Fin m → ℤ), (kz1Homotopy m α).1 (em1OfAdj (m + 1) (Fin.cons x v)) =
      ∑ k ∈ intInterval x, α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k v))) := fun x v => by
    change ∑ k ∈ intInterval (em1Adj (em1OfAdj (m + 1) (Fin.cons x v)) 0), _ = _
    rw [em1Adj_ofAdj]; rfl
  have h1_eq : ∀ k : ℕ, (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := fun _ => rfl
  have hL : (normCoboundary KZ1 (m + 1) (kz1Homotopy m α)).1 σ =
      (∑ k ∈ intInterval b, α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k w)))) +
      (∑ k ∈ intInterval (a + b), α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k w)))) +
      ∑ r : Fin (m + 1), ∑ k ∈ intInterval a,
        α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (em1Adj (KZ1.δ r.succ (em1OfAdj (m + 1) (Fin.cons b w))))))) := by
    change ∑ i : Fin (m + 3), (kz1Homotopy m α).1 (KZ1.δ i σ) = _
    rw [hσ, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun r _ => ?_)
    · rw [kz1_δ_zero, hval]
    · rw [h1_eq (m + 1), kz1_δ_one, hval]
    · rw [kz1_δ_succ_succ, hval]
  have hR : (kz1Homotopy (m + 1) (normCoboundary KZ1 (m + 2) α)).1 σ =
      (∑ k ∈ intInterval a, (α.1 (em1OfAdj (m + 2) (Fin.cons k (Fin.cons b w))) +
        α.1 (em1OfAdj (m + 2) (Fin.cons (1 + k) (Fin.cons b w))))) +
      (∑ k ∈ intInterval a, α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons (k + b) w)))) +
      ∑ r : Fin (m + 1), ∑ k ∈ intInterval a,
        α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (em1Adj (KZ1.δ r.succ (em1OfAdj (m + 1) (Fin.cons b w))))))) := by
    have hbw : (fun j : Fin (m + 1) => em1Adj σ j.succ) = Fin.cons b w :=
      funext fun j => Fin.cases rfl (fun _ => rfl) j
    change ∑ k ∈ intInterval a, ∑ j : Fin (m + 4),
      α.1 (KZ1.δ j (em1OfAdj (m + 3) (Fin.cons 1 (Fin.cons k (fun j : Fin (m + 1) => em1Adj σ j.succ))))) = _
    rw [hbw]
    have hinner : ∀ k : ℤ, ∑ j : Fin (m + 4),
        α.1 (KZ1.δ j (em1OfAdj (m + 3) (Fin.cons 1 (Fin.cons k (Fin.cons b w))))) =
        (α.1 (em1OfAdj (m + 2) (Fin.cons k (Fin.cons b w))) +
         α.1 (em1OfAdj (m + 2) (Fin.cons (1 + k) (Fin.cons b w)))) +
        α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons (k + b) w))) +
        ∑ r : Fin (m + 1),
          α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (em1Adj (KZ1.δ r.succ (em1OfAdj (m + 1) (Fin.cons b w))))))) := fun k => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc, ← add_assoc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) (Finset.sum_congr rfl fun r _ => ?_)
      · rw [kz1_δ_zero]
      · rw [h1_eq (m + 2), kz1_δ_one]
      · rw [kz1_δ_succ_succ (0 : Fin (m + 2)), h1_eq (m + 1), kz1_δ_one, em1Adj_ofAdj]
      · rw [kz1_δ_succ_succ r.succ, kz1_δ_succ_succ r, em1Adj_ofAdj]
    simp_rw [hinner, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
  have htel : ∑ k ∈ intInterval a, (α.1 (em1OfAdj (m + 2) (Fin.cons k (Fin.cons b w))) +
      α.1 (em1OfAdj (m + 2) (Fin.cons (1 + k) (Fin.cons b w)))) = α.1 σ := by
    simp_rw [add_comm (1 : ℤ)]
    rw [sum_intInterval_telescope a (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons k (Fin.cons b w))))]
    have h0 : α.1 (em1OfAdj (m + 2) (Fin.cons 0 (Fin.cons b w))) = 0 :=
      α.2 _ ((em1_mem_degenerate_iff _).mpr ⟨0, by rw [em1Adj_ofAdj]; rfl⟩)
    rw [h0, zero_add, ← hσ]
  have hsh := sum_intInterval_shift a b (fun k => α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k w))))
  change (normCoboundary KZ1 (m + 1) (kz1Homotopy m α)).1 σ +
    (kz1Homotopy (m + 1) (normCoboundary KZ1 (m + 2) α)).1 σ = α.1 σ
  rw [hL, hR, htel, ← hsh]
  set X := ∑ k ∈ intInterval b, α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k w)))
  set Y := ∑ k ∈ intInterval (a + b), α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k w)))
  set Z := ∑ r : Fin (m + 1), ∑ k ∈ intInterval a,
    α.1 (em1OfAdj (m + 2) (Fin.cons 1 (Fin.cons k (em1Adj (KZ1.δ r.succ (em1OfAdj (m + 1) (Fin.cons b w)))))))
  calc ((X + Y) + Z) + ((α.1 σ + (Y + X)) + Z)
      = (X + X) + (Y + Y) + (Z + Z) + α.1 σ := by abel
    _ = α.1 σ := by rw [zmod2_add_self X, zmod2_add_self Y, zmod2_add_self Z]; simp only [zero_add]

/-- Every cohomology group `H^{m + 2}(K(ℤ, 1); 𝔽₂)` vanishes (`K(ℤ, 1) ≃ S¹`). -/
theorem em_Z_one_cohomology_subsingleton (m : ℕ) :
    Subsingleton (Mod2CapProduct.Cohomology (simplicialEM ℤ 1) (m + 2)) := by
  have _ : Subsingleton (NormCohomology KZ1 (m + 2)) := ⟨fun x y => by
    refine Quotient.inductionOn₂' x y fun c₁ c₂ => ?_
    change normCohomologyMk KZ1 (m + 2) c₁ = normCohomologyMk KZ1 (m + 2) c₂
    rw [← sub_eq_zero, ← map_sub]
    have hc : normCoboundary KZ1 (m + 2) (c₁.1 - c₂.1) = 0 := by rw [map_sub, c₁.2, c₂.2, sub_self]
    have hsp := kz1Homotopy_spec m (c₁.1 - c₂.1)
    rw [hc, show (kz1Homotopy (m + 1) 0).1 = 0 from funext fun _ => by simp [kz1Homotopy], add_zero] at hsp
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨kz1Homotopy m (c₁.1 - c₂.1), Subtype.ext (Subtype.ext hsp)⟩⟩
  exact (normCohomologyEquiv KZ1 (m + 2)).symm.toEquiv.subsingleton

/-- Every `H^q(K(ℤ, 1); 𝔽₂)` is finite-dimensional over `𝔽₂`. -/
theorem em_Z_one_cohomology_finite (q : ℕ) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM ℤ 1) q) := by
  match q with
  | 0 =>
    have : Finite (KZ1 _⦋0⦌) := Finite.of_equiv (Fin 0 → ℤ) (em1Equiv 0).symm
    have : Finite (Mod2CapProduct.cocycles KZ1 0) := Subtype.finite
    have : Finite (Mod2CapProduct.Cohomology KZ1 0) :=
      Finite.of_surjective (cohomologyMk KZ1 0) (Submodule.mkQ_surjective _)
    exact module_finite_of_finite
  | 1 =>
    let ev : Mod2CapProduct.cocycles KZ1 1 →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun c => c.1 (em1OfAdj 1 (fun _ => 1)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun c hc => by
      have hadd : ∀ a b : ℤ, c.1 (em1OfAdj 1 (fun _ => a + b)) =
          c.1 (em1OfAdj 1 (fun _ => a)) + c.1 (em1OfAdj 1 (fun _ => b)) := fun a b => by
        let σ := em1OfAdj 2 (Fin.cons a (Fin.cons b Fin.elim0))
        have hd := congrFun c.2 σ
        rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_three, Pi.zero_apply] at hd
        have heq1 : ∀ x : ℤ, (Fin.cons x Fin.elim0 : Fin 1 → ℤ) = fun _ => x := fun x =>
          funext fun j => by rw [Fin.eq_zero j]; rfl
        have hd0 : KZ1.δ 0 σ = em1OfAdj 1 (fun _ => b) := (kz1_δ_zero a _).trans (congrArg (em1OfAdj 1) (heq1 b))
        have hd1 : KZ1.δ 1 σ = em1OfAdj 1 (fun _ => a + b) := (kz1_δ_one a b _).trans (congrArg (em1OfAdj 1) (heq1 (a + b)))
        have hd2 : KZ1.δ 2 σ = em1OfAdj 1 (fun _ => a) :=
          (kz1_δ_succ_succ (0 : Fin 1) a _).trans (congrArg (em1OfAdj 1) (funext fun j => by rw [Fin.eq_zero j]; rfl))
        rw [hd0, hd1, hd2] at hd
        calc c.1 (em1OfAdj 1 (fun _ => a + b))
            = (c.1 (em1OfAdj 1 (fun _ => b)) + c.1 (em1OfAdj 1 (fun _ => a + b)) + c.1 (em1OfAdj 1 (fun _ => a))) +
              (c.1 (em1OfAdj 1 (fun _ => a)) + c.1 (em1OfAdj 1 (fun _ => b))) := by
                calc _ = (c.1 (em1OfAdj 1 (fun _ => a)) + c.1 (em1OfAdj 1 (fun _ => a))) +
                      (c.1 (em1OfAdj 1 (fun _ => b)) + c.1 (em1OfAdj 1 (fun _ => b))) +
                      c.1 (em1OfAdj 1 (fun _ => a + b)) := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
                  _ = _ := by abel
          _ = c.1 (em1OfAdj 1 (fun _ => a)) + c.1 (em1OfAdj 1 (fun _ => b)) := by rw [hd, zero_add]
      have h0 : c.1 (em1OfAdj 1 (fun _ => 0)) = 0 := by have h := hadd 0 0; rw [add_zero, zmod2_add_self] at h; exact h
      have hnat : ∀ n : ℕ, c.1 (em1OfAdj 1 (fun _ => (n : ℤ))) = 0 := fun n => by
        induction n with
        | zero => exact h0
        | succ n ih =>
          have h := hadd (n : ℤ) 1
          rw [ih, show c.1 (em1OfAdj 1 (fun _ => 1)) = 0 from hc, add_zero] at h; simpa [Nat.cast_succ] using h
      have hint : ∀ a : ℤ, c.1 (em1OfAdj 1 (fun _ => a)) = 0 := fun a => by
        rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
        · exact hnat n
        · have h := hadd (-(n : ℤ)) (n : ℤ); rw [neg_add_cancel, h0, hnat n, add_zero] at h; exact h.symm
      apply Subtype.ext; funext σ; rw [← (em1Equiv 1).symm_apply_apply σ]
      have hσ : em1Equiv 1 σ = fun _ => em1Adj σ 0 := funext fun j => by rw [Fin.eq_zero j]; rfl
      change c.1 (em1OfAdj 1 (em1Equiv 1 σ)) = 0; rw [hσ]; exact hint _
    have : Finite (Mod2CapProduct.cocycles KZ1 1) := Finite.of_injective ev hev_inj
    have : Finite (Mod2CapProduct.Cohomology KZ1 1) :=
      Finite.of_surjective (cohomologyMk KZ1 1) (Submodule.mkQ_surjective _)
    exact module_finite_of_finite
  | m + 2 =>
    have : Subsingleton (Mod2CapProduct.Cohomology KZ1 (m + 2)) := em_Z_one_cohomology_subsingleton m
    exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] Mod2CapProduct.Cohomology KZ1 (m + 2))
      (fun _ => ⟨0, Subsingleton.elim _ _⟩)

/-! ### 3. `K(ℤ, n)` for All `n ≥ 1` and All Finitely Generated Abelian Groups -/

private def emH0Equiv (G : Type) [AddCommGroup G] (n : ℕ) (hn : 1 ≤ n) :
    Mod2CapProduct.Cohomology (simplicialEM G n) 0 ≃ₗ[ZMod 2] ZMod 2 :=
  LinearEquiv.ofBijective (evalAtBasepoint (simplicialEMBase G n))
    ⟨fun x y hxy => by rw [em_H0_connected G n hn x, em_H0_connected G n hn y, hxy],
     fun c => ⟨c • SimplicialSerre.cohomologyOne (simplicialEM G n), by
       rw [map_smul, show evalAtBasepoint (simplicialEMBase G n) (SimplicialSerre.cohomologyOne (simplicialEM G n)) = 1 from rfl,
         smul_eq_mul, mul_one]⟩⟩

/-- For every `n ≥ 1` and `q : ℕ`, `H^q(K(ℤ, n); 𝔽₂)` is finite-dimensional over `𝔽₂`. -/
theorem em_Z_cohomology_finite (n : ℕ) (hn : 1 ≤ n) :
    ∀ q, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM ℤ n) q) := by
  induction n, hn using Nat.le_induction with
  | base => exact em_Z_one_cohomology_finite
  | succ n hn ih =>
    have hT := hasTrivialMonodromyAt_emPathFibration ℤ n hn
    exact finite_type_of_acyclic_serre (serreDGA (emPathFibration ℤ n))
      (Mod2CapProduct.Cohomology (simplicialEM ℤ (n + 1)))
      (Mod2CapProduct.Cohomology (simplicialEM ℤ n))
      (fun p q => serreE2EquivGen (emPathTrivialFibration ℤ n) p q (hT q))
      ((serreDGACohomologyEquiv (emPathFibration ℤ n) 0).trans (emPath_H0_equiv ℤ n))
      (fun m => have := emPath_contractible ℤ n m; (serreDGACohomologyEquiv (emPathFibration ℤ n) (m + 1)).toEquiv.subsingleton)
      ih (emH0Equiv ℤ n hn)

/-- Simplicial isomorphism `K(G₁, n) ≅ K(G₂, n)` induced by an additive equivalence `G₁ ≃+ G₂`. -/
def emEquivIso {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (e : G₁ ≃+ G₂) (n : ℕ) :
    simplicialEM G₁ n ≅ simplicialEM G₂ n where
  hom :=
    { app := fun _ => TypeCat.ofHom fun α => ⟨fun φ => e (α.1 φ), funext fun σ => by
        simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]
        have h := congrFun α.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply] at h
        rw [← map_zero e, ← h, map_sum]; exact Finset.sum_congr rfl fun i _ => (map_zsmul e _ _).symm⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun α => ⟨fun φ => e.symm (α.1 φ), funext fun σ => by
        simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]
        have h := congrFun α.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply] at h
        rw [← map_zero e.symm, ← h, map_sum]; exact Finset.sum_congr rfl fun i _ => (map_zsmul e.symm _ _).symm⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by ext q α; apply Subtype.ext; funext φ; exact e.symm_apply_apply _
  inv_hom_id := by ext q α; apply Subtype.ext; funext φ; exact e.apply_symm_apply _

/-- Simplicial isomorphism `K(G₁ × G₂, n) ≅ K(G₁, n) ⊗ K(G₂, n)`. -/
def emProdIso (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂] (n : ℕ) :
    simplicialEM (G₁ × G₂) n ≅ simplicialEM G₁ n ⊗ simplicialEM G₂ n where
  hom :=
    { app := fun _ => TypeCat.ofHom fun α =>
        (⟨fun φ => (α.1 φ).1, funext fun σ => by
            have h := congrArg Prod.fst (congrFun α.2 σ)
            simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, Prod.fst_sum] at h ⊢; exact h⟩,
         ⟨fun φ => (α.1 φ).2, funext fun σ => by
            have h := congrArg Prod.snd (congrFun α.2 σ)
            simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, Prod.snd_sum] at h ⊢; exact h⟩)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun p =>
        ⟨fun φ => (p.1.1 φ, p.2.1 φ), funext fun σ => Prod.ext
          (by have h := congrFun p.1.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, Prod.fst_sum] at h ⊢; exact h)
          (by have h := congrFun p.2.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, Prod.snd_sum] at h ⊢; exact h)⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ => Prod.eta _))
  inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ => rfl)

private lemma cohomology_finite_of_iso {X Y : SSet.{0}} (e : X ≅ Y) (q : ℕ)
    [Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology Y q)] :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology X q) := by
  let le : Mod2CapProduct.Cohomology Y q ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology X q :=
    LinearEquiv.ofLinearMap (Mod2CapProduct.cohomologyMap e.hom q) (Mod2CapProduct.cohomologyMap e.inv q)
      (LinearMap.ext fun u => Quotient.inductionOn' u fun c => congrArg (cohomologyMk X q) (Subtype.ext (funext fun σ =>
        congrArg c.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋q⦌)) σ))))
      (LinearMap.ext fun u => Quotient.inductionOn' u fun c => congrArg (cohomologyMk Y q) (Subtype.ext (funext fun σ =>
        congrArg c.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋q⦌)) σ))))
  exact Module.Finite.equiv le

private lemma em_fin_Z_cohomology_finite (r n : ℕ) (hn : 1 ≤ n) :
    ∀ q, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (Fin r → ℤ) n) q) := by
  induction r with
  | zero => exact em_mod2_cohomology_finite_of_finite (Fin 0 → ℤ) n
  | succ r ih =>
    let e : (Fin (r + 1) → ℤ) ≃+ ℤ × (Fin r → ℤ) :=
      { toFun := fun f => (f 0, fun j => f j.succ), invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    intro q
    have : ∀ k, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM ℤ n) k) := em_Z_cohomology_finite n hn
    have : ∀ k, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (Fin r → ℤ) n) k) := ih
    have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM ℤ n ⊗ simplicialEM (Fin r → ℤ) n) q) :=
      prod_cohomology_finite (simplicialEM ℤ n) (simplicialEM (Fin r → ℤ) n) q
    exact cohomology_finite_of_iso ((emEquivIso e n).trans (emProdIso ℤ (Fin r → ℤ) n)) q

/-- **Finite-Type Mod-2 Cohomology of `K(G, n)`:** for every finitely generated abelian group `G`
and every `n ≥ 1`, `H^q(K(G, n); 𝔽₂)` is finite-dimensional over `𝔽₂` in every degree `q`. -/
theorem em_mod2_cohomology_finite (G : Type) [AddCommGroup G] [AddGroup.FG G]
    (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM G n) q) := by
  obtain ⟨r, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let T := DirectSum ι (fun i => ZMod (p i ^ e i))
  have : ∀ i : ι, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have : Finite T := Finite.of_equiv (∀ i : ι, ZMod (p i ^ e i))
    (DFinsupp.equivFunOnFintype (β := fun i : ι => ZMod (p i ^ e i))).symm
  let f' : G ≃+ (Fin r → ℤ) × T :=
    f.trans (AddEquiv.prodCongr (Finsupp.addEquivFunOnFinite : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ)) (AddEquiv.refl T))
  have : ∀ k, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (Fin r → ℤ) n) k) :=
    em_fin_Z_cohomology_finite r n hn
  have : ∀ k, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM T n) k) :=
    em_mod2_cohomology_finite_of_finite T n
  have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (Fin r → ℤ) n ⊗ simplicialEM T n) q) :=
    prod_cohomology_finite (simplicialEM (Fin r → ℤ) n) (simplicialEM T n) q
  exact cohomology_finite_of_iso ((emEquivIso f' n).trans (emProdIso (Fin r → ℤ) T n)) q

/-- Concrete non-vacuous sanity check: `K(ℤ, 2)`, `K(ℤ/4, 3)`, `K(ℤ/3, 2)`, and `K(ℤ × ℤ/2, 2)`
all have finite-dimensional mod-2 cohomology in every degree `q`, and `H²(K(ℤ, 1); 𝔽₂) = 0`. -/
theorem emFiniteTypeCohomology_sanity (q : ℕ) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM ℤ 2) q) ∧
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (ZMod 4) 3) q) ∧
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (ZMod 3) 2) q) ∧
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (simplicialEM (ℤ × ZMod 2) 2) q) ∧
    Subsingleton (Mod2CapProduct.Cohomology (simplicialEM ℤ 1) 2) :=
  ⟨em_mod2_cohomology_finite ℤ 2 (by omega) q,
   em_mod2_cohomology_finite (ZMod 4) 3 (by omega) q,
   em_mod2_cohomology_finite (ZMod 3) 2 (by omega) q,
   em_mod2_cohomology_finite (ℤ × ZMod 2) 2 (by omega) q,
   em_Z_one_cohomology_subsingleton 0⟩

end SymmetryPhysics.Topology.GeometricBordism.EMFiniteType
