/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPSerreExact

/-!
# Low-Degree Mod-`p` Cohomology of `K(ℤ, 1)` and `K(ℤ, 2)`

Establishes the base cases and spectral sequence helpers for `K(ℤ, m)` mod-`p` cohomology:

1. **Simplicial cone on `K(G, 1)` (`em1Cone`, `em1Cone_δ0`, `em1Cone_δ1`, `em1Cone_δ_succ`,
   `em1Cone_zero_eq_σ0`, `em1Cone_self`):** shared simplicial homotopy operator on `simplicialEM G 1`.
2. **Exact signed contraction for `K(ℤ, 1)` (`kz1_modP_vanish_ge_two`):** `H^q(K(ℤ, 1); 𝔽_p) = 0`
   for all `q ≥ 2`.
3. **Multiplicative Serre SS helpers and `H^*(K(ℤ, 2); 𝔽_p) = 𝔽_p[ι_2]` (`kz2_modP_cohomology`):**
   vanishes in odd degrees and is 1-dimensional spanned by `kz2Pow p k ≠ 0` in even degree `2 * k`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped BigOperators Classical TensorProduct
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.KanLoopPi
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.ModPSerre

namespace SymmetryPhysics.Topology.GeometricBordism.ModPKZ

/-! ### 1. Simplicial Cone on `K(G, 1)` and Signed Contraction for `K(ℤ, 1)` -/

section EM1Cone

def em1PairSimp (r : ℕ) (a b : Fin (r + 1)) (hab : a ≤ b) : (Δ[r] : SSet.{0}) _⦋1⦌ :=
  stdSimplex.objMk.{0} (m := op ⦋1⦌)
    ⟨fun x => if x = 0 then a else b, fun x y hxy => by fin_cases x <;> fin_cases y <;> simp [hab] at hxy ⊢⟩

def em1TripleSimp (r : ℕ) (a b c : Fin (r + 1)) (hab : a ≤ b) (hbc : b ≤ c) : (Δ[r] : SSet.{0}) _⦋2⦌ :=
  stdSimplex.objMk.{0} (m := op ⦋2⦌)
    ⟨fun x => if x = 0 then a else if x = 1 then b else c, fun x y hxy => by
      fin_cases x <;> fin_cases y <;> simp [hab, hbc, le_trans hab hbc] at hxy ⊢⟩

lemma em1_cocycle_triple {G : Type} [AddCommGroup G] {r : ℕ} (α : (simplicialEM G 1) _⦋r⦌)
    (a b c : Fin (r + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    α.1 (em1PairSimp r b c hbc) - α.1 (em1PairSimp r a c (le_trans hab hbc)) + α.1 (em1PairSimp r a b hab) = 0 := by
  have h := congrFun α.2 (em1TripleSimp r a b c hab hbc)
  simp only [SimplicialEM.coboundary_apply, Pi.zero_apply] at h; rw [Fin.sum_univ_three] at h
  have h0 : (Δ[r] : SSet.{0}).δ 0 (em1TripleSimp r a b c hab hbc) = em1PairSimp r b c hbc := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have h1 : (Δ[r] : SSet.{0}).δ 1 (em1TripleSimp r a b c hab hbc) = em1PairSimp r a c (le_trans hab hbc) := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have h2 : (Δ[r] : SSet.{0}).δ 2 (em1TripleSimp r a b c hab hbc) = em1PairSimp r a b hab := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  rw [h0, h1, h2] at h; simpa [sub_eq_add_neg] using h

lemma em1_pair_diag {G : Type} [AddCommGroup G] {r : ℕ} (α : (simplicialEM G 1) _⦋r⦌) (a : Fin (r + 1)) :
    α.1 (em1PairSimp r a a le_rfl) = 0 := by simpa using em1_cocycle_triple α a a a le_rfl le_rfl

private def em1ConeVal {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r⦌) (a b : Fin (r + 2)) : G :=
  Fin.cases (Fin.cases 0 (fun j => g + α.1 (em1PairSimp r 0 j (Fin.zero_le j))) b)
    (fun i => Fin.cases 0 (fun j => if hij : i ≤ j then α.1 (em1PairSimp r i j hij) else 0) b) a

/-- Cone operator on `simplicialEM G 1` prepending an edge labeled `g : G`. -/
def em1Cone {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r⦌) : (simplicialEM G 1) _⦋r + 1⦌ :=
  ⟨fun φ => em1ConeVal g α (φ 0) (φ 1), funext fun τ => by
    have h01 : τ 0 ≤ τ 1 := stdSimplex.monotone_apply τ (by decide)
    have h12 : τ 1 ≤ τ 2 := stdSimplex.monotone_apply τ (by decide)
    have hd0 : (Δ[r + 1] : SSet.{0}).δ 0 τ = em1PairSimp (r + 1) (τ 1) (τ 2) h12 := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    have hd1 : (Δ[r + 1] : SSet.{0}).δ 1 τ = em1PairSimp (r + 1) (τ 0) (τ 2) (le_trans h01 h12) := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    have hd2 : (Δ[r + 1] : SSet.{0}).δ 2 τ = em1PairSimp (r + 1) (τ 0) (τ 1) h01 := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]; rw [Fin.sum_univ_three, hd0, hd1, hd2]
    change (1 : ℤ) • em1ConeVal g α (τ 1) (τ 2) + (-1 : ℤ) • em1ConeVal g α (τ 0) (τ 2) + ((-1 : ℤ) ^ 2) • em1ConeVal g α (τ 0) (τ 1) = 0
    have hgoal : ∀ (a b c : Fin (r + 2)), a ≤ b → b ≤ c →
        (1 : ℤ) • em1ConeVal g α b c + (-1 : ℤ) • em1ConeVal g α a c + ((-1 : ℤ) ^ 2) • em1ConeVal g α a b = 0 := by
      intro a b c hab hbc; refine Fin.cases (fun hab => ?_) (fun i hab => ?_) a hab
      · refine Fin.cases (fun _ => Fin.cases (by simp [em1ConeVal]) (fun k => by simp [em1ConeVal]; abel) c) (fun j hbc => ?_) b hbc
        refine Fin.cases (fun h => absurd h (by simp)) (fun k hjk => ?_) c hbc
        have hjk' : j ≤ k := Fin.succ_le_succ_iff.mp hjk
        have hcoc := em1_cocycle_triple α 0 j k (Fin.zero_le j) hjk'
        simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ, dif_pos hjk', one_zsmul, neg_one_zsmul, show (-1 : ℤ) ^ 2 = 1 by decide]
        rw [← hcoc]; abel
      · refine Fin.cases (fun h _ => absurd h (by simp)) (fun j hij hbc => ?_) b hab hbc
        refine Fin.cases (fun h => absurd h (by simp)) (fun k hjk => ?_) c hbc
        have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij; have hjk' : j ≤ k := Fin.succ_le_succ_iff.mp hjk
        have hcoc := em1_cocycle_triple α i j k hij' hjk'
        simp only [em1ConeVal, Fin.cases_succ, dif_pos hij', dif_pos hjk', dif_pos (le_trans hij' hjk'),
          one_zsmul, neg_one_zsmul, show (-1 : ℤ) ^ 2 = 1 by decide]; rw [← hcoc]; abel
    exact hgoal (τ 0) (τ 1) (τ 2) h01 h12⟩

lemma em1Cone_δ0 {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r⦌) :
    (simplicialEM G 1).δ 0 (em1Cone g α) = α := by
  apply Subtype.ext; funext φ; have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  change em1ConeVal g α ((0 : Fin (r + 2)).succAbove (φ 0)) ((0 : Fin (r + 2)).succAbove (φ 1)) = α.1 φ
  simp only [em1ConeVal, Fin.succAbove_zero, Fin.cases_succ, dif_pos hle]
  exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))

lemma em1Cone_δ1 {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r + 1⦌) :
    (simplicialEM G 1).δ 1 (em1Cone g α) = em1Cone (g + α.1 (em1PairSimp (r + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) := by
  apply Subtype.ext; funext φ; have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  have hsa0 : (1 : Fin (r + 3)).succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp)
  have hsas : ∀ j : Fin (r + 1), (1 : Fin (r + 3)).succAbove j.succ = j.succ.succ := fun j => Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])
  have hd : ∀ (a b : Fin (r + 1)) (hab : a ≤ b), ((simplicialEM G 1).δ 0 α).1 (em1PairSimp r a b hab) =
      α.1 (em1PairSimp (r + 1) a.succ b.succ (Fin.succ_le_succ_iff.mpr hab)) := fun a b hab => congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
  have hgoal : ∀ (a b c : Fin (r + 2)), a ≤ b → b ≤ c →
      em1ConeVal g α ((1 : Fin (r + 3)).succAbove a) ((1 : Fin (r + 3)).succAbove b) =
      em1ConeVal (g + α.1 (em1PairSimp (r + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) a b := by
    intro a b _ hab _
    refine Fin.cases (fun _ => ?_) (fun i hab => ?_) a hab
    · refine Fin.cases (by rw [hsa0]; rfl) (fun j => ?_) b
      rw [hsa0, hsas j]; simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ, hd 0 j (Fin.zero_le j)]
      have hcoc := em1_cocycle_triple α 0 (Fin.succ 0) j.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
      have hsum : α.1 (em1PairSimp (r + 1) 0 j.succ (Fin.zero_le _)) = α.1 (em1PairSimp (r + 1) 0 (Fin.succ 0) (Fin.zero_le _)) +
          α.1 (em1PairSimp (r + 1) (Fin.succ 0) j.succ (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))) :=
        eq_of_sub_eq_zero ((by abel : _ = -(α.1 (em1PairSimp (r + 1) (Fin.succ 0) j.succ _) -
          α.1 (em1PairSimp (r + 1) 0 j.succ _) + α.1 (em1PairSimp (r + 1) 0 (Fin.succ 0) _))).trans (by rw [hcoc, neg_zero]))
      rw [hsum, ← add_assoc]; rfl
    · refine Fin.cases (fun h => absurd h (by simp)) (fun j hij => ?_) b hab
      have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij
      rw [hsas i, hsas j]; simp only [em1ConeVal, Fin.cases_succ, dif_pos hij', dif_pos (Fin.succ_le_succ_iff.mpr hij')]; exact (hd i j hij').symm
  exact hgoal (φ 0) (φ 1) (φ 1) hle le_rfl

lemma em1Cone_δ_succ {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r + 1⦌) (s : Fin (r + 2)) (hs : s ≠ 0) :
    (simplicialEM G 1).δ s.succ (em1Cone g α) = em1Cone g ((simplicialEM G 1).δ s α) := by
  apply Subtype.ext; funext φ; have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  have hsa0 : s.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
  have hsas : ∀ j : Fin (r + 1), s.succ.succAbove j.succ = (s.succAbove j).succ := fun j => Fin.succ_succAbove_succ s j
  have hs0 : s.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_of_ne_zero hs)
  have hgoal : ∀ (a b : Fin (r + 2)), a ≤ b →
      em1ConeVal g α (s.succ.succAbove a) (s.succ.succAbove b) = em1ConeVal g ((simplicialEM G 1).δ s α) a b := by
    intro a b hab; refine Fin.cases (fun _ => ?_) (fun i hab => ?_) a hab
    · refine Fin.cases (by rw [hsa0]; rfl) (fun j => ?_) b
      rw [hsa0, hsas j]; simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ]; congr 1
      exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x; exact congrArg Fin.val hs0.symm; rfl))
    · refine Fin.cases (fun h => absurd h (by simp)) (fun j hij => ?_) b hab
      have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij; have hsij : s.succAbove i ≤ s.succAbove j := s.succAbove_le_succAbove_iff.mpr hij'
      rw [hsas i, hsas j]; simp only [em1ConeVal, Fin.cases_succ, dif_pos hij', dif_pos hsij]
      exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
  exact hgoal (φ 0) (φ 1) hle

lemma em1Cone_zero_eq_σ0 {G : Type} [AddCommGroup G] {r : ℕ} (α : (simplicialEM G 1) _⦋r⦌) :
    em1Cone (0 : G) α = (simplicialEM G 1).σ 0 α := by
  apply Subtype.ext; funext φ; have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  have hgoal : ∀ (a b : Fin (r + 2)) (hab : a ≤ b),
      em1ConeVal 0 α a b = α.1 (em1PairSimp r ((0 : Fin (r + 1)).predAbove a) ((0 : Fin (r + 1)).predAbove b) (Fin.predAbove_right_monotone 0 hab)) := by
    intro a b hab; refine Fin.cases (fun h0 => Fin.cases (fun _ => (em1_pair_diag α 0).symm) (fun j _ => by simp [em1ConeVal]) b h0)
      (fun i hi => Fin.cases (fun h => absurd h (by simp)) (fun j hij => by have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij; simp [em1ConeVal, dif_pos hij']) b hi) a hab
  exact (hgoal (φ 0) (φ 1) hle).trans (congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)))

lemma em1Cone_self {G : Type} [AddCommGroup G] {r : ℕ} (α : (simplicialEM G 1) _⦋r + 1⦌) :
    em1Cone (α.1 (em1PairSimp (r + 1) 0 (Fin.succ 0) (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) = α := by
  apply Subtype.ext; funext φ; have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  have hd : ∀ (a b : Fin (r + 1)) (hab : a ≤ b), ((simplicialEM G 1).δ 0 α).1 (em1PairSimp r a b hab) =
      α.1 (em1PairSimp (r + 1) a.succ b.succ (Fin.succ_le_succ_iff.mpr hab)) := fun a b hab => congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
  have hgoal : ∀ (a b : Fin (r + 2)) (hab : a ≤ b),
      em1ConeVal (α.1 (em1PairSimp (r + 1) 0 (Fin.succ 0) (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) a b = α.1 (em1PairSimp (r + 1) a b hab) := by
    intro a b hab; refine Fin.cases (fun h0 => ?_) (fun i hi => ?_) a hab
    · refine Fin.cases (fun _ => (em1_pair_diag α 0).symm) (fun j _ => ?_) b h0
      simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ, hd 0 j (Fin.zero_le j)]
      have hcoc := em1_cocycle_triple α 0 (Fin.succ 0) j.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
      exact eq_of_sub_eq_zero ((by abel : _ = α.1 (em1PairSimp (r + 1) (Fin.succ 0) j.succ _) -
        α.1 (em1PairSimp (r + 1) 0 j.succ _) + α.1 (em1PairSimp (r + 1) 0 (Fin.succ 0) _)).trans hcoc)
    · refine Fin.cases (fun h => absurd h (by simp)) (fun j hij => ?_) b hi
      have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij; simp only [em1ConeVal, Fin.cases_succ, dif_pos hij']; exact hd i j hij'
  exact (hgoal (φ 0) (φ 1) hle).trans (congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)))

lemma em1Cone_firstEdge {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r⦌) :
    (em1Cone g α).1 (em1PairSimp (r + 1) 0 (Fin.succ 0) (Fin.zero_le _)) = g := by
  change em1ConeVal g α 0 (Fin.succ 0) = g; simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ, em1_pair_diag α 0, add_zero]

private def signedIntSum (p : ℕ) (a : ℤ) (f : ℤ → ZMod p) : ZMod p :=
  if 0 ≤ a then ∑ k ∈ Finset.range a.toNat, f (k : ℤ) else -(∑ k ∈ Finset.range (-a).toNat, f (a + (k : ℤ)))

private lemma signedIntSum_add_one (p : ℕ) (a : ℤ) (f : ℤ → ZMod p) :
    signedIntSum p (a + 1) f = signedIntSum p a f + f a := by
  unfold signedIntSum; by_cases ha : 0 ≤ a
  · rw [if_pos (by omega : 0 ≤ a + 1), if_pos ha, show (a + 1).toNat = a.toNat + 1 by omega, Finset.sum_range_succ, Int.toNat_of_nonneg ha]
  · by_cases ha1 : a = -1
    · subst ha1; simp
    · rw [if_neg (by omega : ¬0 ≤ a + 1), if_neg ha, show (-a).toNat = (-(a + 1)).toNat + 1 by omega, Finset.sum_range_succ', Int.ofNat_zero, add_zero]
      have hshift : ∑ k ∈ Finset.range (-(a + 1)).toNat, f (a + ↑(k + 1)) = ∑ k ∈ Finset.range (-(a + 1)).toNat, f (a + 1 + ↑k) :=
        Finset.sum_congr rfl fun k _ => congrArg f (by omega)
      rw [hshift]; ring

private lemma signedIntSum_add (p : ℕ) (a b : ℤ) (f : ℤ → ZMod p) :
    signedIntSum p (a + b) f = signedIntSum p a f + signedIntSum p b (fun k => f (a + k)) := by
  induction b using Int.induction_on with
  | zero => simp [signedIntSum]
  | succ n ih => rw [show a + (↑n + 1) = (a + ↑n) + 1 by omega, signedIntSum_add_one, signedIntSum_add_one, ih, add_assoc]
  | pred n ih =>
    have h1 := signedIntSum_add_one p (a + (-↑n - 1)) f; have h2 := signedIntSum_add_one p (-↑n - 1) (fun k => f (a + k))
    rw [show a + (-↑n - 1) + 1 = a + -↑n by omega] at h1; rw [show (-↑n - 1 : ℤ) + 1 = -↑n by omega] at h2
    rw [ih] at h1; linear_combination h2 - h1

private lemma signedIntSum_telescope (p : ℕ) (a : ℤ) (g : ℤ → ZMod p) :
    signedIntSum p a (fun k => g k - g (k + 1)) = g 0 - g a := by
  induction a using Int.induction_on with
  | zero => simp [signedIntSum]
  | succ n ih => rw [signedIntSum_add_one, ih]; ring
  | pred n ih =>
    have h := signedIntSum_add_one p (-↑n - 1) (fun k => g k - g (k + 1))
    rw [show (-↑n - 1 : ℤ) + 1 = -↑n by omega, ih] at h; linear_combination -h

private lemma signedIntSum_sum {ι : Type*} (p : ℕ) (s : Finset ι) (a : ℤ) (f : ι → ℤ → ZMod p) :
    signedIntSum p a (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, signedIntSum p a (f i) := by
  unfold signedIntSum; split_ifs; exact Finset.sum_comm; rw [Finset.sum_comm, Finset.sum_neg_distrib]

private lemma signedIntSum_const_mul (p : ℕ) (a : ℤ) (c : ZMod p) (f : ℤ → ZMod p) :
    signedIntSum p a (fun k => c * f k) = c * signedIntSum p a f := by unfold signedIntSum; split_ifs <;> simp [Finset.mul_sum]

/-- `H^q(K(ℤ, 1); 𝔽_p) = 0` for every `q ≥ 2` and every `p : ℕ`. -/
theorem kz1_modP_vanish_ge_two (p : ℕ) (m : ℕ) : Subsingleton (ModPCohomology p (simplicialEM ℤ 1) (m + 2)) := by
  suffices h0 : ∀ u : ModPCohomology p (simplicialEM ℤ 1) (m + 2), u = 0 from ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  intro u; obtain ⟨v, rfl⟩ := (modPNormCohomologyEquiv p (simplicialEM ℤ 1) (m + 2)).surjective u
  refine Quotient.inductionOn' v fun c => ?_
  change modPCohomologyMk p (simplicialEM ℤ 1) (m + 2) ⟨c.1.1, congrArg Subtype.val c.2⟩ = 0
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨fun γ => -signedIntSum p (γ.1 (em1PairSimp (m + 1) 0 (Fin.succ 0) (Fin.zero_le _)))
      (fun k => c.1.1 (em1Cone (1 : ℤ) (em1Cone k ((simplicialEM ℤ 1).δ 0 γ)))), Subtype.ext <| funext fun α => ?_⟩
  let a : ℤ := α.1 (em1PairSimp (m + 2) 0 (Fin.succ 0) (Fin.zero_le _))
  let β := (simplicialEM ℤ 1).δ 0 α; let b : ℤ := β.1 (em1PairSimp (m + 1) 0 (Fin.succ 0) (Fin.zero_le _))
  have hsplit : ∀ k : ℤ, (0 : ZMod p) = c.1.1 (em1Cone k β) - c.1.1 (em1Cone (k + 1) β) +
      c.1.1 (em1Cone (1 : ℤ) (em1Cone (k + b) ((simplicialEM ℤ 1).δ 0 β))) +
      ∑ s : Fin (m + 1), (-1 : ZMod p) ^ (s.val + 3) * c.1.1 (em1Cone (1 : ℤ) (em1Cone k ((simplicialEM ℤ 1).δ s.succ β))) := fun k => by
    have h0 : modPCoboundary p (simplicialEM ℤ 1) (m + 2) c.1.1 (em1Cone (1 : ℤ) (em1Cone k β)) = 0 := congrFun (congrArg Subtype.val c.2) _
    rw [modPCoboundary_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
    have hd0 : (simplicialEM ℤ 1).δ 0 (em1Cone (1 : ℤ) (em1Cone k β)) = em1Cone k β := em1Cone_δ0 1 _
    have hd1 : (simplicialEM ℤ 1).δ (Fin.succ 0) (em1Cone (1 : ℤ) (em1Cone k β)) = em1Cone (k + 1) β := by
      change (simplicialEM ℤ 1).δ 1 (em1Cone (1 : ℤ) (em1Cone k β)) = _
      rw [em1Cone_δ1, show (em1Cone k β).1 (em1PairSimp (m + 2) 0 1 (Fin.zero_le _)) = k from em1Cone_firstEdge k β, em1Cone_δ0]
      exact congrArg (fun x => em1Cone x β) (add_comm 1 k)
    have hd2 : (simplicialEM ℤ 1).δ (Fin.succ (Fin.succ 0)) (em1Cone (1 : ℤ) (em1Cone k β)) =
        em1Cone (1 : ℤ) (em1Cone (k + b) ((simplicialEM ℤ 1).δ 0 β)) := by
      rw [em1Cone_δ_succ 1 _ (Fin.succ 0) (Fin.succ_ne_zero 0)]; exact congrArg (em1Cone (1 : ℤ)) (em1Cone_δ1 k β)
    have hds : ∀ s : Fin (m + 1), (simplicialEM ℤ 1).δ s.succ.succ.succ (em1Cone (1 : ℤ) (em1Cone k β)) =
        em1Cone (1 : ℤ) (em1Cone k ((simplicialEM ℤ 1).δ s.succ β)) := fun s => by
      rw [em1Cone_δ_succ 1 _ s.succ.succ (Fin.succ_ne_zero _), em1Cone_δ_succ k _ s.succ (Fin.succ_ne_zero _)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, neg_mul, show (-1 : ZMod p) ^ (0 + 1) = -1 by ring,
      show (-1 : ZMod p) ^ (0 + 1 + 1) = 1 by ring, hd0, hd1, hd2, hds] at h0; linear_combination -h0
  have hsum := congrArg (signedIntSum p a) (funext hsplit)
  have h0sum : signedIntSum p a (fun _ => (0 : ZMod p)) = 0 := by unfold signedIntSum; split_ifs <;> simp
  have htele : signedIntSum p a (fun k => c.1.1 (em1Cone k β) - c.1.1 (em1Cone (k + 1) β)) = -c.1.1 α := by
    rw [signedIntSum_telescope, em1Cone_zero_eq_σ0, c.1.2 _ ((simplicialEM ℤ 1).σ_mem_degenerate 0 β), em1Cone_self α, zero_sub]
  have hab : ((simplicialEM ℤ 1).δ 1 α).1 (em1PairSimp (m + 1) 0 (Fin.succ 0) (Fin.zero_le _)) = b + a := by
    have h12 : (Fin.succ (0 : Fin (m + 2))) ≤ (Fin.succ 0).succ := Fin.succ_le_succ_iff.mpr (Fin.zero_le _)
    have hcoc1 := em1_cocycle_triple α 0 (Fin.succ 0) (Fin.succ 0).succ (Fin.zero_le _) h12
    have hδ0 : b = α.1 (em1PairSimp (m + 2) (Fin.succ 0) (Fin.succ 0).succ h12) := congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
    have hδ1 : ((simplicialEM ℤ 1).δ 1 α).1 (em1PairSimp (m + 1) 0 (Fin.succ 0) (Fin.zero_le _)) = α.1 (em1PairSimp (m + 2) 0 (Fin.succ 0).succ (Fin.zero_le _)) :=
      congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
    rw [hδ0, hδ1]; linarith
  have hδ0δ1 : (simplicialEM ℤ 1).δ 0 ((simplicialEM ℤ 1).δ 1 α) = (simplicialEM ℤ 1).δ 0 β :=
    ConcreteCategory.congr_hom ((simplicialEM ℤ 1).δ_comp_δ (i := 0) (j := 0) le_rfl) α
  have hδs_a : ∀ s : Fin (m + 1), ((simplicialEM ℤ 1).δ s.succ.succ α).1 (em1PairSimp (m + 1) 0 (Fin.succ 0) (Fin.zero_le _)) = a := fun s =>
    congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by
      ext x; fin_cases x
      · exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt s.succ.succ 0 (Fin.lt_def.mpr (by simp)))
      · exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt s.succ.succ (Fin.succ 0) (Fin.lt_def.mpr (by simp)))))
  have hδ0δs : ∀ s : Fin (m + 1), (simplicialEM ℤ 1).δ 0 ((simplicialEM ℤ 1).δ s.succ.succ α) = (simplicialEM ℤ 1).δ s.succ β := fun s =>
    ConcreteCategory.congr_hom ((simplicialEM ℤ 1).δ_comp_δ (i := 0) (j := s.succ) (Fin.zero_le _)) α
  have h2term : signedIntSum p a (fun k => c.1.1 (em1Cone (1 : ℤ) (em1Cone (k + b) ((simplicialEM ℤ 1).δ 0 β)))) =
      signedIntSum p (b + a) (fun k => c.1.1 (em1Cone (1 : ℤ) (em1Cone k ((simplicialEM ℤ 1).δ 0 β)))) -
      signedIntSum p b (fun k => c.1.1 (em1Cone (1 : ℤ) (em1Cone k ((simplicialEM ℤ 1).δ 0 β)))) := by
    have hadd := signedIntSum_add p b a (fun k => c.1.1 (em1Cone (1 : ℤ) (em1Cone k ((simplicialEM ℤ 1).δ 0 β))))
    rw [show (fun k : ℤ => c.1.1 (em1Cone (1 : ℤ) (em1Cone (k + b) ((simplicialEM ℤ 1).δ 0 β)))) =
      (fun k : ℤ => c.1.1 (em1Cone (1 : ℤ) (em1Cone (b + k) ((simplicialEM ℤ 1).δ 0 β)))) from
      funext fun k => congrArg (fun x => c.1.1 (em1Cone (1 : ℤ) (em1Cone x ((simplicialEM ℤ 1).δ 0 β)))) (add_comm k b)]
    linear_combination -hadd
  have hsum_add : ∀ f g : ℤ → ZMod p, signedIntSum p a (fun k => f k + g k) = signedIntSum p a f + signedIntSum p a g := fun f g => by
    unfold signedIntSum; split_ifs; exact Finset.sum_add_distrib; rw [Finset.sum_add_distrib]; ring
  rw [h0sum, hsum_add, hsum_add, htele, h2term, signedIntSum_sum] at hsum; simp_rw [signedIntSum_const_mul] at hsum
  change modPCoboundary p (simplicialEM ℤ 1) (m + 1) _ α = c.1.1 α
  rw [modPCoboundary_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, show (-1 : ZMod p) ^ (0 + 1) = -1 by ring, neg_mul]
  simp only [show (Fin.succ (0 : Fin (m + 2))) = 1 from rfl, hab, hδ0δ1, hδs_a, hδ0δs]
  rw [Finset.sum_congr rfl fun s _ => show (-1 : ZMod p) ^ (s.val + 2) * (-signedIntSum p a fun k => c.1.1 (em1Cone 1 (em1Cone k ((simplicialEM ℤ 1).δ s.succ β)))) =
    (-1 : ZMod p) ^ (s.val + 3) * signedIntSum p a (fun k => c.1.1 (em1Cone 1 (em1Cone k ((simplicialEM ℤ 1).δ s.succ β)))) by rw [pow_succ]; ring]
  linear_combination -hsum

end EM1Cone

/-! ### 2. Basic `K(G, m)` Cohomology & Spectral Sequence Helpers -/

section EMHelpers

variable (p : ℕ)

lemma page_subsingleton_of_lt {C : FilteredModPDGA p} {t s n : ℕ} (h : n < s) : Subsingleton (C.Page t s n) :=
  ⟨fun a b => Quotient.inductionOn' a fun x => Quotient.inductionOn' b fun y =>
    congrArg _ (Subtype.ext ((C.eq_zero_of_mem_F_of_lt h x.2.1).trans (C.eq_zero_of_mem_F_of_lt h y.2.1).symm))⟩

lemma castA_mul {C : FilteredModPDGA p} {m₁ m₁' m₂ m₂' n : ℕ}
    (h₁ : m₁ = m₁') (h₂ : m₂ = m₂') (hn : m₁' + m₂' = n) (a : C.A m₁) (b : C.A m₂) :
    C.castA hn (C.mul (C.castA h₁ a) (C.castA h₂ b)) = C.castA (by omega) (C.mul a b) := by
  subst h₁; subst h₂; rfl

lemma pageCast_self {C : FilteredModPDGA p} {r s n : ℕ} (hs : s = s) (hn : n = n) (x : C.Page r s n) :
    C.pageCast r hs hn x = x :=
  Quotient.inductionOn' x fun z => by change C.pageCast r hs hn (C.pageMk r s n z) = C.pageMk r s n z; rw [C.pageCast_mk]; rfl

lemma dPage_eMul_base {C : FilteredModPDGA p} {r s q : ℕ} (hr : 2 ≤ r) (hrq : r ≤ q + 1) (x : C.E r s 0) (y : C.E r 0 q) :
    C.dPage r s q hrq (C.pageCast r (rfl : s + 0 = s) (by omega : (s + 0) + (0 + q) = s + q) (C.eMul r x y)) =
      (-1 : ZMod p) ^ s • C.pageCast r (by omega : s + (0 + r) = s + r) (by omega : (s + (0 + r)) + (0 + (q + 1 - r)) = (s + r) + (q + 1 - r))
        (C.eMul r x (C.dPage r 0 q hrq y)) := by
  refine Quotient.inductionOn' x fun z₁ => Quotient.inductionOn' y fun z₂ => ?_
  have hleib := C.diff_pageMul r (C.pageMk r s (s + 0) z₁) (C.pageMk r 0 (0 + q) z₂)
  have hdx0 : C.diff r s (s + 0) (C.pageMk r s (s + 0) z₁) = 0 := (page_subsingleton_of_lt p (by omega)).elim _ 0
  rw [hdx0, map_zero, LinearMap.zero_apply, map_zero] at hleib
  replace hleib := hleib.trans (zero_add _)
  simp only [C.pageMul_mk, C.diff_mk, C.pageCast_mk] at hleib
  have hcast := congrArg (C.pageCast r (rfl : s + 0 + r = s + r) (by omega : (s + 0) + (0 + q) + 1 = (s + r) + (q + 1 - r))) hleib
  rw [map_smul, C.pageCast_mk] at hcast
  have hcastR := C.pageCast_mk r (rfl : s + 0 + r = s + r) (by omega : (s + 0) + (0 + q) + 1 = (s + r) + (q + 1 - r))
    ⟨C.castA (by omega : (s + 0) + (0 + q + 1) = (s + 0) + (0 + q) + 1) (C.mul z₁.1 (C.d (0 + q) z₂.1)),
      C.castA_mem_Z (by omega) (by
        have hdz₂ : C.d (0 + q) z₂.1 ∈ C.Z r r (0 + q + 1) := by simpa only [Nat.zero_add] using C.d_mem_Z z₂.2
        exact C.mul_mem_Z z₁.2 hdz₂)⟩
  replace hcast := hcast.trans (congrArg ((-1 : ZMod p) ^ (s + 0) • ·) hcastR)
  change C.dPage r s q hrq (C.pageCast r (rfl : s + 0 = s) (by omega : (s + 0) + (0 + q) = s + q)
      (C.eMul r (C.pageMk r s (s + 0) z₁) (C.pageMk r 0 (0 + q) z₂))) =
    (-1 : ZMod p) ^ s • C.pageCast r (by omega) (by omega)
      (C.eMul r (C.pageMk r s (s + 0) z₁) (C.dPage r 0 q hrq (C.pageMk r 0 (0 + q) z₂)))
  simp only [FilteredModPDGA.dPage, FilteredModPDGA.eMul, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_toLinearMap, C.pageMul_mk, C.diff_mk, C.pageCast_mk]
  dsimp only [Nat.add_zero]; rw [C.diff_mk, C.pageCast_mk]
  refine Eq.trans ?_ (hcast.trans ?_)
  · congr 1; apply Subtype.ext; dsimp only; rw [C.castA_trans, C.castA_d, C.castA_trans]; rfl
  · simp only [add_zero]; congr 2; apply Subtype.ext; dsimp only; rw [C.castA_trans, C.castA_trans]
    exact (castA_mul p rfl _ _ z₁.1 (C.d _ z₂.1)).symm

lemma emPath_E2_subsingleton_of_fiber {m r q : ℕ} (hF : Subsingleton (ModPCohomology p (simplicialEM ℤ m) q)) :
    Subsingleton ((modPSerreDGA p (emPathFibration ℤ m)).E 2 r q) := by
  have : Subsingleton (ModPNormCohomology p (simplicialEM ℤ m) q) := (modPNormCohomologyEquiv p _ q).toEquiv.subsingleton_congr.mpr hF
  exact (modPSerreDGA p (emPathFibration ℤ m)).subsingleton_E_of_page ((modPE1FunEquiv p (emPathTrivialFibration ℤ m) r q).toEquiv.subsingleton) 2 (by omega)

lemma emPath_total_subsingleton {m n : ℕ} (hn : 1 ≤ n) :
    Subsingleton ((modPSerreDGA p (emPathFibration ℤ m)).Cohomology n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (modPNormCohomologyEquiv p _ (k + 1)).toEquiv.subsingleton_congr.mpr (emPath_modP_contractible p ℤ m k)

lemma emPath_incoming_zero_of_sub {C : FilteredModPDGA p} {t s n : ℕ}
    (h : t ≤ s → Subsingleton (C.Page t (s - t) (n - 1))) : ∀ x ∈ C.incomingRange t s n, x = 0 := by
  intro x hx; unfold FilteredModPDGA.incomingRange at hx
  split_ifs at hx with hts
  · rcases hx with ⟨w, rfl⟩; rw [(h hts.1).elim w 0, map_zero]
  · exact hx

lemma emPath_outgoing_zero_of_sub {C : FilteredModPDGA p} {t s n : ℕ}
    (h : Subsingleton (C.Page t (s + t) (n + 1))) : ∀ y : C.Page t s n, C.diff t s n y = 0 := fun _ => h.elim _ 0

lemma dPage_two_one_bijective_of_acyclic {C : FilteredModPDGA p}
    (hH : ∀ n ≥ 1, Subsingleton (C.Cohomology n)) (hE2 : ∀ s q, 2 ≤ q → Subsingleton (C.E 2 s q)) (r : ℕ) :
    Function.Bijective (C.dPage 2 r 1 (by omega)) := by
  have hsurj : Function.Surjective (C.dPage 2 r 1 (by omega)) := by
    have hs := C.diff_to_base_surjective_of_acyclic (n := r + 2) (r₀ := 2) le_rfl (by omega)
      (hH (r + 2) (by omega)) (fun t ht _ _ => C.subsingleton_E_of_page (hE2 _ _ (by omega)) t ht)
    intro y; obtain ⟨w, hw⟩ := hs (C.pageCast 2 rfl (by omega : (r + 2) + (1 + 1 - 2) = r + 2) y)
    refine ⟨C.pageCast 2 (by omega : r + 2 - 2 = r) (by omega : r + 2 - 1 = r + 1) w,
      (C.pageCast 2 rfl (by omega : (r + 2) + (1 + 1 - 2) = r + 2)).injective ?_⟩
    rw [← hw]; refine Quotient.inductionOn' w fun z => ?_
    change C.pageCast 2 rfl (by omega) (C.pageCast 2 rfl (by omega)
        (C.diff 2 r (r + 1) (C.pageCast 2 (by omega) (by omega) (C.pageMk 2 (r + 2 - 2) (r + 2 - 1) z)))) =
      C.pageCast 2 (by omega) (by omega) (C.diff 2 (r + 2 - 2) (r + 2 - 1) (C.pageMk 2 (r + 2 - 2) (r + 2 - 1) z))
    rw [C.pageCast_mk, C.diff_mk, C.pageCast_mk, C.pageCast_mk, C.diff_mk, C.pageCast_mk]; rfl
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => ?_), hsurj⟩
  have hxker : x ∈ LinearMap.ker (C.diff 2 r (r + 1)) := by
    rw [LinearMap.mem_ker]
    exact (C.pageCast 2 rfl (by omega : (r + 1) + 1 = (r + 2) + (1 + 1 - 2))).injective
      ((show C.pageCast 2 rfl _ (C.diff 2 r (r + 1) x) = 0 from LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
  have hE3 : Subsingleton (C.E 3 r 1) := by
    have hconv := C.convergenceEquiv (r := r + 3) (s := r) (q := 1) (by omega) (by omega)
    have hAG : Subsingleton (C.AssocGraded r 1) := ⟨fun a b => Submodule.Quotient.induction_on _ a fun u =>
      Submodule.Quotient.induction_on _ b fun v => congrArg _ (Subtype.ext ((hH (r + 1) (by omega)).elim u.1 v.1))⟩
    have hiso := C.pageIsoOfRange (by omega : 3 ≤ r + 3) r (r + 1)
      (fun t ht _ => emPath_incoming_zero_of_sub p fun hts =>
        (C.pageCast t rfl (by omega : r + 1 - 1 = (r - t) + t)).toEquiv.subsingleton_congr.mpr
          (C.subsingleton_E_of_page (hE2 _ t (by omega)) t (by omega)))
      (fun t ht _ => emPath_outgoing_zero_of_sub p (page_subsingleton_of_lt p (by omega)))
    exact hiso.toEquiv.subsingleton_congr.mp (hconv.toEquiv.subsingleton_congr.mpr hAG)
  have hq := ((C.pageSuccEquiv 2 r (r + 1)).toEquiv.subsingleton_congr.mp hE3).elim (Submodule.Quotient.mk ⟨x, hxker⟩) 0
  exact emPath_incoming_zero_of_sub p (fun h2r =>
    (C.pageCast 2 rfl (by omega : r + 1 - 1 = (r - 2) + 2)).toEquiv.subsingleton_congr.mpr (hE2 _ 2 le_rfl))
    x (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hq))

variable [Fact (Nat.Prime p)]

/-- For any abelian group `G` and `m ≥ 1`, `H^0(K(G, m); 𝔽_p) ≃ₗ 𝔽_p`. -/
def em_modP_H0_equiv (G : Type) [AddCommGroup G] (m : ℕ) (hm : 1 ≤ m) :
    ModPCohomology p (simplicialEM G m) 0 ≃ₗ[ZMod p] ZMod p :=
  (modPNormCohomologyEquiv p (simplicialEM G m) 0).symm.trans <|
    h0EvalEquiv p (simplicialEMBase G m) (modP_h0_eq_smul_one_of_connected p (simplicialEMBase G m) (kanPi_simplicialEM_ne G (by omega)))

lemma em_modP_H0_equiv_one (G : Type) [AddCommGroup G] (m : ℕ) (hm : 1 ≤ m) :
    em_modP_H0_equiv p G m hm (modPCohomologyOne p _) = 1 := by
  unfold em_modP_H0_equiv h0EvalEquiv
  change modPEvalAtBasepoint p _ (modPNormCohomologyEquiv p _ 0 ((modPNormCohomologyEquiv p _ 0).symm (modPCohomologyOne p _))) = 1
  rw [LinearEquiv.apply_symm_apply]; rfl

lemma em_modP_vanish_lt (G : Type) [AddCommGroup G] {m q : ℕ} (hq0 : 0 < q) (hqm : q < m) :
    Subsingleton (ModPCohomology p (simplicialEM G m) q) :=
  (modPCohomologyEquivSimp p _ q).toEquiv.subsingleton_congr.mpr
    (hurewicz_cohomology_vanish (ZMod p) (simplicialEMBase G m) hq0 hqm fun j hj => kanPi_simplicialEM_ne G (by omega))

/-- For `m ≥ 1`, `H^m(K(ℤ, m); 𝔽_p) ≃ₗ 𝔽_p`. -/
def kz_modP_Hm_equiv (m : ℕ) (hm : 1 ≤ m) : ModPCohomology p (simplicialEM ℤ m) m ≃ₗ[ZMod p] ZMod p := by
  cases m with
  | zero => exact absurd hm (by omega)
  | succ k =>
    let eAdd : ModPCohomology p (simplicialEM ℤ (k + 1)) (k + 1) ≃+ ZMod p :=
      (modPCohomologyEquivSimp p _ (k + 1)).trans <|
        (hurewicz_cohomology_equiv (ZMod p) (simplicialEMBase ℤ (k + 1)) k fun j hj => kanPi_simplicialEM_ne ℤ (by omega)).trans <|
          { toFun := fun φ => φ ((kanPi_simplicialEM_self_succ ℤ k).symm 1)
            invFun := fun c =>
              ({ toFun := fun z : ℤ => (z : ZMod p) * c, map_zero' := by simp, map_add' := fun _ _ => by simp [add_mul] } : ℤ →+ ZMod p).comp
                (kanPi_simplicialEM_self_succ ℤ k).toAddMonoidHom
            left_inv := fun φ => AddMonoidHom.ext fun x => by
              let n : ℤ := kanPi_simplicialEM_self_succ ℤ k x
              have hx : x = n • (kanPi_simplicialEM_self_succ ℤ k).symm 1 :=
                (kanPi_simplicialEM_self_succ ℤ k).injective (by rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one])
              change (n : ZMod p) * φ ((kanPi_simplicialEM_self_succ ℤ k).symm 1) = φ x
              rw [hx, map_zsmul, zsmul_eq_mul]
            right_inv := fun c => by simp
            map_add' := fun _ _ => rfl }
    exact
      { toAddEquiv := eAdd
        map_smul' := fun c x => by
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod p) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
          change eAdd ((n : ZMod p) • x) = (n : ZMod p) • eAdd x
          rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul] }

/-- Canonical generator `ι_m ∈ H^m(K(ℤ, m); 𝔽_p)` (`m ≥ 1`). -/
def kzGen (m : ℕ) (hm : 1 ≤ m) : ModPCohomology p (simplicialEM ℤ m) m := (kz_modP_Hm_equiv p m hm).symm 1

lemma kzGen_ne_zero (m : ℕ) (hm : 1 ≤ m) : kzGen p m hm ≠ 0 := fun h =>
  one_ne_zero ((LinearEquiv.apply_symm_apply _ 1).symm.trans ((congrArg _ h).trans (map_zero _)))

lemma finite_of_equiv_zmod {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (e : V ≃ₗ[ZMod p] ZMod p) : Module.Finite (ZMod p) V :=
  Module.Finite.equiv e.symm

lemma tmul_ne_zero_zmodP {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[ZMod p] w ≠ 0 := by
  let bV := Module.Basis.ofVectorSpace (ZMod p) V; let bW := Module.Basis.ofVectorSpace (ZMod p) W
  obtain ⟨i, hi⟩ : ∃ i, bV.repr v i ≠ 0 := by by_contra h; push Not at h; exact hv (bV.repr.injective ((Finsupp.ext h).trans (map_zero _).symm))
  obtain ⟨j, hj⟩ : ∃ j, bW.repr w j ≠ 0 := by by_contra h; push Not at h; exact hw (bW.repr.injective ((Finsupp.ext h).trans (map_zero _).symm))
  intro h0
  let φ : V ⊗[ZMod p] W →ₗ[ZMod p] ZMod p := TensorProduct.lift
    { toFun := fun a => { toFun := fun b => bV.repr a i * bW.repr b j, map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp; ring }
  have h1 := congrArg φ h0; simp only [φ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, map_zero] at h1
  exact mul_ne_zero hi hj h1

lemma emPath_E2_subsingleton_of_base {m r q : ℕ} (hm : 1 ≤ m) [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ m) q)]
    (hB : Subsingleton (ModPCohomology p (simplicialEM ℤ (m + 1)) r)) :
    Subsingleton ((modPSerreDGA p (emPathFibration ℤ m)).E 2 r q) :=
  (modPSerreE2EquivGen p (emPathTrivialFibration ℤ m) r q (hasTrivialModPMonodromyAt_emPathFibration p ℤ m hm q)).toEquiv.subsingleton_congr.mpr
    ⟨fun a b => by
      have hz : ∀ x : ModPCohomology p (simplicialEM ℤ (m + 1)) r ⊗[ZMod p] ModPCohomology p (simplicialEM ℤ m) q, x = 0 := fun x =>
        TensorProduct.induction_on x rfl (fun u v => by rw [hB.elim u 0, TensorProduct.zero_tmul]) (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
      exact (hz a).trans (hz b).symm⟩

def emPath_base_equiv_E2 {m r : ℕ} (hm : 1 ≤ m) [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ m) 0)] :
    (modPSerreDGA p (emPathFibration ℤ m)).E 2 r 0 ≃ₗ[ZMod p] ModPCohomology p (simplicialEM ℤ (m + 1)) r :=
  (modPSerreE2EquivGen p (emPathTrivialFibration ℤ m) r 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ m hm 0)).trans <|
    (TensorProduct.congr (LinearEquiv.refl (ZMod p) _) (em_modP_H0_equiv p ℤ m hm)).trans (TensorProduct.rid (ZMod p) _)

lemma emPath_base_equiv_E2_symm_tmul {m r : ℕ} (hm : 1 ≤ m)
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ m) 0)] (v : ModPCohomology p (simplicialEM ℤ (m + 1)) r) :
    emPath_base_equiv_E2 p hm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ m) r 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ m hm 0)).symm
      (v ⊗ₜ[ZMod p] modPCohomologyOne p _)) = v := by
  unfold emPath_base_equiv_E2
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul, em_modP_H0_equiv_one, one_smul]

end EMHelpers

/-! ### 3. `H^*(K(ℤ, 2); 𝔽_p) = 𝔽_p[ι_2]` -/

section KZ2

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Cup powers `ι_2^k ∈ H^{2k}(K(ℤ, 2); 𝔽_p)`. -/
def kz2Pow (k : ℕ) : ModPCohomology p (simplicialEM ℤ 2) (2 * k) :=
  match k with
  | 0 => modPCohomologyOne p _
  | k + 1 => modPCup p _ (kz2Pow k) (kzGen p 2 (by omega))

omit [Fact (Nat.Prime p)] in
private lemma kz2_d2_bijective (r : ℕ) : Function.Bijective ((modPSerreDGA p (emPathFibration ℤ 1)).dPage 2 r 1 (by omega)) :=
  dPage_two_one_bijective_of_acyclic p (fun _ hn => emPath_total_subsingleton p hn)
    (fun _ q hq => by obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩; exact emPath_E2_subsingleton_of_fiber p (kz1_modP_vanish_ge_two p m)) r

omit [Fact (Nat.Prime p)] in
lemma modPCohomologyCast_rfl (S : SSet.{0}) {n : ℕ} (x : ModPCohomology p S n) :
    modPCohomologyCast p S rfl x = x :=
  Quotient.inductionOn' x fun _ => congrArg (modPCohomologyMk p S n) (Subtype.ext (funext fun _ => rfl))

lemma eMul_E2_symm_cast {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r₁ q₁ r₂ q₂ r q : ℕ) (hr : r₁ + r₂ = r) (hq : q₁ + q₂ = q)
    [Module.Finite (ZMod p) (ModPNormCohomology p F q₁)] [Module.Finite (ZMod p) (ModPNormCohomology p F q₂)]
    [Module.Finite (ZMod p) (ModPNormCohomology p F q)]
    (hT₁ : HasTrivialModPMonodromyAt p T q₁) (hT₂ : HasTrivialModPMonodromyAt p T q₂) (hT : HasTrivialModPMonodromyAt p T q)
    (a₁ : ModPCohomology p B r₁) (b₁ : ModPCohomology p F q₁) (a₂ : ModPCohomology p B r₂) (b₂ : ModPCohomology p F q₂) :
    (modPSerreDGA p pMap).pageCast 2 hr (by omega : (r₁ + r₂) + (q₁ + q₂) = r + q)
      ((modPSerreDGA p pMap).eMul 2 ((modPSerreE2EquivGen p T r₁ q₁ hT₁).symm (a₁ ⊗ₜ[ZMod p] b₁))
        ((modPSerreE2EquivGen p T r₂ q₂ hT₂).symm (a₂ ⊗ₜ[ZMod p] b₂))) =
      (modPSerreE2EquivGen p T r q hT).symm
        ((-1 : ZMod p) ^ (r₁ * q₂) • (modPCohomologyCast p B hr (modPCup p B a₁ a₂) ⊗ₜ[ZMod p] modPCohomologyCast p F hq (modPCup p F b₁ b₂))) := by
  subst hr; subst hq; rw [pageCast_self p rfl rfl, modPCohomologyCast_rfl, modPCohomologyCast_rfl]
  have h := modPSerreE2EquivGen_mul p T r₁ q₁ r₂ q₂ hT₁ hT₂ hT a₁ b₁ a₂ b₂
  rw [← h, LinearEquiv.symm_apply_apply]

private lemma kz2_d2_step (k : ℕ) (c₀ : ZMod p)
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 1) 0)] [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 1) 1)]
    (hdx : (modPSerreDGA p (emPathFibration ℤ 1)).dPage 2 0 1 (by omega)
      ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) 0 1 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1)).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 1 le_rfl)) =
      (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) 2 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0)).symm ((c₀ • kzGen p 2 (by omega)) ⊗ₜ modPCohomologyOne p _)) :
    (modPSerreDGA p (emPathFibration ℤ 1)).dPage 2 (2 * k) 1 (by omega)
      ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) (2 * k) 1 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1)).symm (kz2Pow p k ⊗ₜ kzGen p 1 le_rfl)) =
      (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) (2 * k + 2) 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0)).symm ((c₀ • kz2Pow p (k + 1)) ⊗ₜ modPCohomologyOne p _) := by
  have hsign : (-1 : ZMod p) ^ (2 * k) = 1 := by rw [pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow]
  have hmul := eMul_E2_symm_cast p (emPathTrivialFibration ℤ 1) (2 * k) 0 0 1 (2 * k) 1 rfl (Nat.zero_add 1)
    (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1)
    (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1) (kz2Pow p k) (modPCohomologyOne p _) (modPCohomologyOne p _) (kzGen p 1 le_rfl)
  rw [modPCup_one_right, modPCohomologyCast_rfl, modPCup_one_left, mul_one, hsign, one_smul] at hmul
  have heq2 := eMul_E2_symm_cast p (emPathTrivialFibration ℤ 1) (2 * k) 0 2 0 (2 * k + 2) 0 rfl rfl
    (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0)
    (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0) (kz2Pow p k) (modPCohomologyOne p _) (c₀ • kzGen p 2 (by omega)) (modPCohomologyOne p _)
  simp only [mul_zero, pow_zero, one_smul, map_smul, modPCup_one_right, modPCohomologyCast_rfl] at heq2
  have hleib := dPage_eMul_base p (C := modPSerreDGA p (emPathFibration ℤ 1)) (r := 2) (s := 2 * k) (q := 1) le_rfl (by omega)
    ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) (2 * k) 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0)).symm (kz2Pow p k ⊗ₜ modPCohomologyOne p _))
    ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) 0 1 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1)).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 1 le_rfl))
  rw [hmul, hdx, hsign, one_smul] at hleib; exact hleib.trans heq2

/-- **`H^*(K(ℤ, 2); 𝔽_p) = 𝔽_p[ι_2]`:** vanishes in odd degrees and is 1-dimensional spanned by
`kz2Pow p k ≠ 0` in even degree `2 * k`. -/
theorem kz2_modP_cohomology :
    (∀ k : ℕ, Subsingleton (ModPCohomology p (simplicialEM ℤ 2) (2 * k + 1))) ∧
    (∀ k : ℕ, kz2Pow p k ≠ 0 ∧ ∀ u : ModPCohomology p (simplicialEM ℤ 2) (2 * k), ∃ c : ZMod p, u = c • kz2Pow p k) := by
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 1) 0) :=
    finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 0).trans (em_modP_H0_equiv p ℤ 1 le_rfl))
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 1) 1) :=
    finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 1).trans (kz_modP_Hm_equiv p 1 le_rfl))
  have hodd : ∀ k : ℕ, Subsingleton (ModPCohomology p (simplicialEM ℤ 2) (2 * k + 1)) := by
    intro k; induction k with
    | zero => exact em_modP_vanish_lt p ℤ (by omega) (by omega)
    | succ k ih =>
      exact (emPath_base_equiv_E2 p le_rfl).toEquiv.subsingleton_congr.mp
        ((LinearEquiv.ofBijective _ (kz2_d2_bijective p (2 * k + 1))).toEquiv.subsingleton_congr.mp
          (emPath_E2_subsingleton_of_base p (m := 1) (q := 1) le_rfl ih))
  refine ⟨hodd, fun k => ?_⟩
  let d01 : (modPSerreDGA p (emPathFibration ℤ 1)).E 2 2 0 := (modPSerreDGA p (emPathFibration ℤ 1)).dPage 2 0 1 (by omega)
    ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) 0 1 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1)).symm
      (modPCohomologyOne p _ ⊗ₜ kzGen p 1 le_rfl))
  let c₀ : ZMod p := kz_modP_Hm_equiv p 2 (by omega) (emPath_base_equiv_E2 p (r := 2) le_rfl d01)
  have hdx_eq : d01 = (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) 2 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0)).symm
      ((c₀ • kzGen p 2 (by omega)) ⊗ₜ modPCohomologyOne p _) := by
    apply (emPath_base_equiv_E2 p (r := 2) le_rfl).injective; apply (kz_modP_Hm_equiv p 2 (by omega)).injective
    rw [emPath_base_equiv_E2_symm_tmul p (r := 2) le_rfl (c₀ • kzGen p 2 (by omega)), map_smul]
    change c₀ = c₀ • (kz_modP_Hm_equiv p 2 (by omega) ((kz_modP_Hm_equiv p 2 (by omega)).symm 1))
    rw [LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  induction k with
  | zero =>
    refine ⟨fun h0 => one_ne_zero ((em_modP_H0_equiv_one p ℤ 2 (by omega)).symm.trans ((congrArg _ h0).trans (map_zero _))),
      fun u => ⟨em_modP_H0_equiv p ℤ 2 (by omega) u, (em_modP_H0_equiv p ℤ 2 (by omega)).injective (by simp [kz2Pow, em_modP_H0_equiv_one])⟩⟩
  | succ k ih =>
    have hd_step := kz2_d2_step p k c₀ hdx_eq
    have hne_rhs : (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) (2 * k + 2) 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0)).symm ((c₀ • kz2Pow p (k + 1)) ⊗ₜ modPCohomologyOne p _) ≠ 0 := by
      rw [← hd_step]; intro h0
      exact tmul_ne_zero_zmodP p ih.1 (kzGen_ne_zero p 1 le_rfl) ((LinearEquiv.apply_symm_apply _ _).symm.trans ((congrArg _ ((kz2_d2_bijective p (2 * k)).1 (h0.trans (map_zero _).symm))).trans (map_zero _)))
    refine ⟨fun hk0 => hne_rhs (by rw [hk0, smul_zero, TensorProduct.zero_tmul, map_zero]), fun u => ?_⟩
    obtain ⟨w, hw⟩ := (kz2_d2_bijective p (2 * k)).2 ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) (2 * k + 2) 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 0)).symm (u ⊗ₜ modPCohomologyOne p _))
    have h1 : ∀ z : ModPCohomology p (simplicialEM ℤ 2) (2 * k) ⊗[ZMod p] ModPCohomology p (simplicialEM ℤ 1) 1, ∃ c : ZMod p, z = c • (kz2Pow p k ⊗ₜ kzGen p 1 le_rfl) := fun z =>
      TensorProduct.induction_on z ⟨0, by simp⟩ (fun a b => by
          obtain ⟨ca, rfl⟩ := ih.2 a
          have hb : b = (kz_modP_Hm_equiv p 1 le_rfl b) • kzGen p 1 le_rfl := (kz_modP_Hm_equiv p 1 le_rfl).injective (by simp [kzGen])
          rw [hb]; exact ⟨ca * kz_modP_Hm_equiv p 1 le_rfl b, by simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]⟩)
        (fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by rw [h1, h2, add_smul]⟩)
    obtain ⟨c, hc⟩ := h1 (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) (2 * k) 1 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1) w)
    have hw' : w = c • (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) (2 * k) 1 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1)).symm (kz2Pow p k ⊗ₜ kzGen p 1 le_rfl) :=
      (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 1) (2 * k) 1 (hasTrivialModPMonodromyAt_emPathFibration p ℤ 1 le_rfl 1)).injective (by rw [hc, map_smul, LinearEquiv.apply_symm_apply])
    rw [hw', map_smul, hd_step] at hw
    have hu := congrArg (emPath_base_equiv_E2 p (r := 2 * k + 2) le_rfl) hw.symm
    rw [map_smul, emPath_base_equiv_E2_symm_tmul p (r := 2 * k + 2) le_rfl u, emPath_base_equiv_E2_symm_tmul p (r := 2 * k + 2) le_rfl (c₀ • kz2Pow p (k + 1)), smul_smul] at hu
    exact ⟨c * c₀, hu⟩

/-- Concrete non-vacuous sanity check at `p = 3`: `H^4(K(ℤ, 2); 𝔽_3)` is nontrivial (`ι_2² ≠ 0`),
while `H^3(K(ℤ, 2); 𝔽_3) = 0`. -/
theorem modPKZLow_sanity :
    kz2Pow 3 2 ≠ 0 ∧ Subsingleton (ModPCohomology 3 (simplicialEM ℤ 2) 3) :=
  ⟨(kz2_modP_cohomology 3).2 2 |>.1, (kz2_modP_cohomology 3).1 1⟩

end KZ2

end SymmetryPhysics.Topology.GeometricBordism.ModPKZ
