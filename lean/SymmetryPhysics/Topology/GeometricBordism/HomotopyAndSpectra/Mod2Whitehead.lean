/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.Mod2WhiteheadTwoTorsion
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialPostnikov
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumGenEM

/-!
# Mod-2 Acyclicity of Odd-Order `K(G, n)` and General Mod-2 Whitehead Theorems

Completes the mod-2 Hurewicz/Whitehead suite at both the space and `KanSpectrum` levels:

1. **Mod-2 acyclicity of odd-order Eilenberg–MacLane spaces (`em_one_mod2_cohomology_vanish_of_odd_card`,
   `em_mod2_cohomology_vanish_of_odd_card`):** explicit transfer contraction on `K(G, 1)` for any
   finite odd-order abelian group `G`, propagated to all `K(G, n)` (`n ≥ 1`) via the acyclic-fiber
   Serre isomorphism on `P_R K(G, n + 1) ⟶ K(G, n + 1)`.
2. **Loop and Postnikov mod-2 acyclicity (`kanLoopSpaceR_cohomology_vanish_of_acyclic`,
   `postnikovStage_acyclic_of_odd_torsion`):** odd-order homotopy groups in degrees `2 ≤ j ≤ m`
   imply mod-2 acyclicity of `P_m X` and `Ω_R P_m X`.
3. **General Mod-2 Whitehead theorems (`odd_torsion_kanPi_of_mod2_vanish`,
   `mod2_whitehead_space`, `mod2_whitehead_two_torsion_inj`, `mod2_whitehead_spectrum`):**
   lowest non-2-divisible homotopy detection for simply connected Kan complexes, odd-torsion
   kernel/cokernel Mod-2 Whitehead at the space level, 2-torsion injectivity/bijectivity
   corollary, and the connective `KanSpectrum` Mod-2 Whitehead theorem.
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop KanLoop KanLoopPi
open SingleGroupKan SimplicialPostnikov Mod2CapProduct NormalizedCochains
open KanSpectrumHofib KanSpectra KanSpectrumGenEM ReducedSSetCohomology SpectrumCohomology
open SteenrodCupI TransgressionSS SerreE2Edge SerreExact

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2Whitehead

/-! ### 1. Mod-2 Acyclicity of `K(G, n)` for Finite Odd-Order Abelian `G` -/

section OddOrderEM

private def pairSimp (r : ℕ) (a b : Fin (r + 1)) (hab : a ≤ b) : (Δ[r] : SSet.{0}) _⦋1⦌ :=
  stdSimplex.objMk.{0} (m := op ⦋1⦌)
    ⟨fun x => if x = 0 then a else b, fun x y hxy => by fin_cases x <;> fin_cases y <;> simp [hab] at hxy ⊢⟩

private def tripleSimp (r : ℕ) (a b c : Fin (r + 1)) (hab : a ≤ b) (hbc : b ≤ c) : (Δ[r] : SSet.{0}) _⦋2⦌ :=
  stdSimplex.objMk.{0} (m := op ⦋2⦌)
    ⟨fun x => if x = 0 then a else if x = 1 then b else c, fun x y hxy => by
      fin_cases x <;> fin_cases y <;> simp [hab, hbc, le_trans hab hbc] at hxy ⊢⟩

private lemma em1_cocycle_triple {G : Type} [AddCommGroup G] {r : ℕ} (α : (simplicialEM G 1) _⦋r⦌)
    (a b c : Fin (r + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    α.1 (pairSimp r b c hbc) - α.1 (pairSimp r a c (le_trans hab hbc)) + α.1 (pairSimp r a b hab) = 0 := by
  have h := congrFun α.2 (tripleSimp r a b c hab hbc)
  simp only [SimplicialEM.coboundary_apply, Pi.zero_apply] at h; rw [Fin.sum_univ_three] at h
  have h0 : (Δ[r] : SSet.{0}).δ 0 (tripleSimp r a b c hab hbc) = pairSimp r b c hbc :=
    SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have h1 : (Δ[r] : SSet.{0}).δ 1 (tripleSimp r a b c hab hbc) = pairSimp r a c (le_trans hab hbc) :=
    SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have h2 : (Δ[r] : SSet.{0}).δ 2 (tripleSimp r a b c hab hbc) = pairSimp r a b hab :=
    SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  rw [h0, h1, h2] at h; simpa [sub_eq_add_neg] using h

private def em1ConeVal {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r⦌)
    (a b : Fin (r + 2)) : G :=
  Fin.cases (Fin.cases 0 (fun j => g + α.1 (pairSimp r 0 j (Fin.zero_le j))) b)
    (fun i => Fin.cases 0 (fun j => if hij : i ≤ j then α.1 (pairSimp r i j hij) else 0) b) a

private def em1Cone {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r⦌) :
    (simplicialEM G 1) _⦋r + 1⦌ :=
  ⟨fun φ => em1ConeVal g α (φ 0) (φ 1), funext fun τ => by
    have h01 : τ 0 ≤ τ 1 := stdSimplex.monotone_apply τ (by decide)
    have h12 : τ 1 ≤ τ 2 := stdSimplex.monotone_apply τ (by decide)
    have h02 : τ 0 ≤ τ 2 := le_trans h01 h12
    have hd0 : (Δ[r + 1] : SSet.{0}).δ 0 τ = pairSimp (r + 1) (τ 1) (τ 2) h12 :=
      SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    have hd1 : (Δ[r + 1] : SSet.{0}).δ 1 τ = pairSimp (r + 1) (τ 0) (τ 2) h02 :=
      SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    have hd2 : (Δ[r + 1] : SSet.{0}).δ 2 τ = pairSimp (r + 1) (τ 0) (τ 1) h01 :=
      SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]; rw [Fin.sum_univ_three, hd0, hd1, hd2]
    change (1 : ℤ) • em1ConeVal g α (τ 1) (τ 2) + (-1 : ℤ) • em1ConeVal g α (τ 0) (τ 2) +
        ((-1 : ℤ) ^ 2) • em1ConeVal g α (τ 0) (τ 1) = 0
    have hgoal : ∀ (a b c : Fin (r + 2)), a ≤ b → b ≤ c →
        (1 : ℤ) • em1ConeVal g α b c + (-1 : ℤ) • em1ConeVal g α a c + ((-1 : ℤ) ^ 2) • em1ConeVal g α a b = 0 := by
      intro a b c hab hbc
      refine Fin.cases (fun hab => ?_) (fun i hab => ?_) a hab
      · refine Fin.cases (fun hbc => ?_) (fun j hbc => ?_) b hbc
        · refine Fin.cases (by simp [em1ConeVal]) (fun k => by simp [em1ConeVal]; abel) c
        · refine Fin.cases (fun h => absurd h (by simp)) (fun k hjk => ?_) c hbc
          have hjk' : j ≤ k := Fin.succ_le_succ_iff.mp hjk
          have hcoc := em1_cocycle_triple α 0 j k (Fin.zero_le j) hjk'
          simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ, dif_pos hjk', one_zsmul, neg_one_zsmul,
            show (-1 : ℤ) ^ 2 = 1 by decide]
          rw [← hcoc]; abel
      · refine Fin.cases (fun h _ => absurd h (by simp)) (fun j hij hbc => ?_) b hab hbc
        refine Fin.cases (fun h => absurd h (by simp)) (fun k hjk => ?_) c hbc
        have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij
        have hjk' : j ≤ k := Fin.succ_le_succ_iff.mp hjk
        have hcoc := em1_cocycle_triple α i j k hij' hjk'
        simp only [em1ConeVal, Fin.cases_succ, dif_pos hij', dif_pos hjk', dif_pos (le_trans hij' hjk'),
          one_zsmul, neg_one_zsmul, show (-1 : ℤ) ^ 2 = 1 by decide]
        rw [← hcoc]; abel
    exact hgoal (τ 0) (τ 1) (τ 2) h01 h12⟩

private lemma em1Cone_δ0 {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r⦌) :
    (simplicialEM G 1).δ 0 (em1Cone g α) = α := by
  apply Subtype.ext; funext φ
  have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  change em1ConeVal g α ((0 : Fin (r + 2)).succAbove (φ 0)) ((0 : Fin (r + 2)).succAbove (φ 1)) = α.1 φ
  simp only [em1ConeVal, Fin.succAbove_zero, Fin.cases_succ, dif_pos hle]
  exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))

private lemma em1Cone_δ1 {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r + 1⦌) :
    (simplicialEM G 1).δ 1 (em1Cone g α) =
      em1Cone (g + α.1 (pairSimp (r + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) := by
  apply Subtype.ext; funext φ
  have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  have hsa0 : (1 : Fin (r + 3)).succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp)
  have hsas : ∀ j : Fin (r + 1), (1 : Fin (r + 3)).succAbove j.succ = j.succ.succ := fun j =>
    Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])
  have hd : ∀ (a b : Fin (r + 1)) (hab : a ≤ b),
      ((simplicialEM G 1).δ 0 α).1 (pairSimp r a b hab) =
        α.1 (pairSimp (r + 1) a.succ b.succ (Fin.succ_le_succ_iff.mpr hab)) :=
    fun a b hab => congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
  change em1ConeVal g α ((1 : Fin (r + 3)).succAbove (φ 0)) ((1 : Fin (r + 3)).succAbove (φ 1)) =
    em1ConeVal (g + α.1 (pairSimp (r + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) (φ 0) (φ 1)
  have hgoal : ∀ (a b : Fin (r + 2)), a ≤ b →
      em1ConeVal g α ((1 : Fin (r + 3)).succAbove a) ((1 : Fin (r + 3)).succAbove b) =
        em1ConeVal (g + α.1 (pairSimp (r + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) a b := by
    intro a b hab
    refine Fin.cases (fun _ => ?_) (fun i hab => ?_) a hab
    · refine Fin.cases ?_ (fun j => ?_) b
      · rw [hsa0]; rfl
      · rw [hsa0, hsas j]; simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ, hd 0 j (Fin.zero_le j)]
        have hcoc := em1_cocycle_triple α 0 (Fin.succ 0) j.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
        have hsum : α.1 (pairSimp (r + 1) 0 j.succ (Fin.zero_le _)) =
            α.1 (pairSimp (r + 1) 0 (Fin.succ 0) (Fin.zero_le _)) +
            α.1 (pairSimp (r + 1) (Fin.succ 0) j.succ (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))) :=
          eq_of_sub_eq_zero ((by abel : _ = -(α.1 (pairSimp (r + 1) (Fin.succ 0) j.succ _) -
            α.1 (pairSimp (r + 1) 0 j.succ _) + α.1 (pairSimp (r + 1) 0 (Fin.succ 0) _))).trans (by rw [hcoc, neg_zero]))
        rw [hsum, ← add_assoc]; rfl
    · refine Fin.cases (fun h => absurd h (by simp)) (fun j hij => ?_) b hab
      have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij
      rw [hsas i, hsas j]; simp only [em1ConeVal, Fin.cases_succ, dif_pos hij', dif_pos (Fin.succ_le_succ_iff.mpr hij')]
      exact (hd i j hij').symm
  exact hgoal (φ 0) (φ 1) hle

private lemma em1Cone_δ_succ {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r + 1⦌)
    (s : Fin (r + 2)) (hs : s ≠ 0) :
    (simplicialEM G 1).δ s.succ (em1Cone g α) = em1Cone g ((simplicialEM G 1).δ s α) := by
  apply Subtype.ext; funext φ
  have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  have hsa0 : s.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
  have hsas : ∀ j : Fin (r + 1), s.succ.succAbove j.succ = (s.succAbove j).succ := fun j =>
    Fin.succ_succAbove_succ s j
  have hs0 : s.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_of_ne_zero hs)
  change em1ConeVal g α (s.succ.succAbove (φ 0)) (s.succ.succAbove (φ 1)) =
    em1ConeVal g ((simplicialEM G 1).δ s α) (φ 0) (φ 1)
  have hgoal : ∀ (a b : Fin (r + 2)), a ≤ b →
      em1ConeVal g α (s.succ.succAbove a) (s.succ.succAbove b) =
        em1ConeVal g ((simplicialEM G 1).δ s α) a b := by
    intro a b hab
    refine Fin.cases (fun _ => ?_) (fun i hab => ?_) a hab
    · refine Fin.cases ?_ (fun j => ?_) b
      · rw [hsa0]; rfl
      · rw [hsa0, hsas j]; simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ]; congr 1
        exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by
          ext x; fin_cases x
          · exact congrArg Fin.val hs0.symm
          · rfl))
    · refine Fin.cases (fun h => absurd h (by simp)) (fun j hij => ?_) b hab
      have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij
      have hsij : s.succAbove i ≤ s.succAbove j := s.succAbove_le_succAbove_iff.mpr hij'
      rw [hsas i, hsas j]; simp only [em1ConeVal, Fin.cases_succ, dif_pos hij', dif_pos hsij]
      exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
  exact hgoal (φ 0) (φ 1) hle

/-- For any finite abelian group `G` of odd cardinality, `H^q(K(G, 1); 𝔽₂) = 0` for all `q > 0`. -/
theorem em_one_mod2_cohomology_vanish_of_odd_card (G : Type) [AddCommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Mod2CapProduct.Cohomology (simplicialEM G 1) q) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : (Fintype.card G : ZMod 2) = 1 := by
    rw [← Nat.card_eq_fintype_card]; rcases hodd with ⟨k, hk⟩
    rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add, Nat.cast_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  suffices h0 : ∀ u : Mod2CapProduct.Cohomology (simplicialEM G 1) (m + 1), u = 0 from
    ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  intro u; refine Submodule.Quotient.induction_on _ u fun c => ?_
  change cohomologyMk _ (m + 1) c = 0
  rw [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun β => ∑ g : G, c.1 (em1Cone g β), Subtype.ext (funext fun α => ?_)⟩
  have hsum0 : (∑ g : G, Mod2CapProduct.coboundary (simplicialEM G 1) (m + 1) c.1 (em1Cone g α)) = 0 :=
    Finset.sum_eq_zero fun g _ => congrFun c.2 (em1Cone g α)
  have hsplit : ∀ g : G, Mod2CapProduct.coboundary (simplicialEM G 1) (m + 1) c.1 (em1Cone g α) =
      c.1 α + ∑ s : Fin (m + 2), c.1 ((simplicialEM G 1).δ s.succ (em1Cone g α)) := fun g => by
    rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_succ, em1Cone_δ0]
  simp_rw [hsplit] at hsum0
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, one_mul] at hsum0
  have htail : (∑ g : G, ∑ s : Fin (m + 2), c.1 ((simplicialEM G 1).δ s.succ (em1Cone g α))) =
      Mod2CapProduct.coboundary (simplicialEM G 1) m (fun β => ∑ g : G, c.1 (em1Cone g β)) α := by
    rw [Finset.sum_comm, Mod2CapProduct.coboundary_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s = 0
    · subst hs
      have h1 : ∀ g : G, (simplicialEM G 1).δ (Fin.succ (0 : Fin (m + 2))) (em1Cone g α) =
          em1Cone (g + α.1 (pairSimp (m + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) :=
        fun g => em1Cone_δ1 g α
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (α.1 (pairSimp (m + 1) 0 1 (Fin.zero_le _))))
        (fun g => c.1 (em1Cone g ((simplicialEM G 1).δ 0 α)))
    · exact Finset.sum_congr rfl fun g _ => congrArg c.1 (em1Cone_δ_succ g α s hs)
  rw [htail] at hsum0
  exact (CharTwo.add_eq_zero.mp hsum0).symm

/-- **Mod-2 acyclicity of odd-order `K(G, n)`:** for any finite abelian group `G` of odd
cardinality and every `n ≥ 1`, `H^q(K(G, n); 𝔽₂) = 0` for all `q > 0`. -/
theorem em_mod2_cohomology_vanish_of_odd_card (G : Type) [AddCommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) :
    ∀ n ≥ 1, ∀ q > 0, Subsingleton (Mod2CapProduct.Cohomology (simplicialEM G n) q) := by
  intro n; induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ q hq
    cases n with
    | zero => exact em_one_mod2_cohomology_vanish_of_odd_card G hodd hq
    | succ n' =>
      let B := simplicialEM G (n' + 2); let b₀ := simplicialEMBase G (n' + 2)
      have hB : ∀ j < 2, Subsingleton (kanPi B b₀ j) := fun _ hj => kanPi_simplicialEM_ne G (by omega)
      have hL0 : Subsingleton (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) 0) :=
        kanLoopSpaceR_connected b₀ (hB 1 (by omega))
      have hLne : ∀ k ≠ n' + 1, Subsingleton (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) k) := fun k hk => by
        cases k with
        | zero => exact hL0
        | succ k' => exact (kanLoopRPiMulEquiv B b₀ k').toEquiv.subsingleton_congr.mpr (kanPi_simplicialEM_ne G (by omega))
      let eG : Additive (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) (n' + 1)) ≃+ G :=
        (MulEquiv.toAdditive (kanLoopRPiMulEquiv B b₀ n')).trans (kanPi_simplicialEM_self_succ G (n' + 1))
      have hLcoh : ∀ r > 0, Subsingleton (Mod2CapProduct.Cohomology (kanLoopSpaceR B b₀) r) := fun r hr =>
        (singleGroupKanEquiv_mod2_of_addEquiv G (kanLoopRBase B b₀) n' hLne eG r).toEquiv.subsingleton_congr.mp
          (ih (by omega) r hr)
      have hbij := cohomology_iso_of_fiber_acyclic (kanPathProjR B b₀) b₀ hB (kanLoopRBase B b₀) hL0 hLcoh hq
      have hP0 : Subsingleton (Mod2CapProduct.Cohomology (kanPathSpaceR B b₀) q) :=
        (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
          (hurewicz_cohomology_vanish (ZMod 2) (kanPathRBase B b₀) hq (Nat.lt_succ_self q)
            (fun j _ => kanPathSpaceR_pi_subsingleton B b₀ j))
      exact ⟨fun a b => hbij.1 (hP0.elim _ _)⟩

end OddOrderEM

/-! ### 2. Postnikov Detection and General Mod-2 Whitehead (Space and Spectrum Levels) -/

section GeneralWhitehead

/-- If `B` is simply connected and mod-2 acyclic (`H^q(B; 𝔽₂) = 0` for all `q > 0`), then
`Ω_R(B, b₀)` is also mod-2 acyclic. -/
theorem kanLoopSpaceR_cohomology_vanish_of_acyclic {B : SSet.{0}} [KanComplex B] (b₀ : B _⦋0⦌)
    (hB : ∀ j < 2, Subsingleton (kanPi B b₀ j))
    (hBcoh : ∀ q > 0, Subsingleton (Mod2CapProduct.Cohomology B q)) :
    ∀ q > 0, Subsingleton (Mod2CapProduct.Cohomology (kanLoopSpaceR B b₀) q) := by
  have hL0 : Subsingleton (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) 0) :=
    kanLoopSpaceR_connected b₀ (hB 1 (by omega))
  intro q; induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hq
    have hP0 : Subsingleton (Mod2CapProduct.Cohomology (kanPathSpaceR B b₀) q) :=
      (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
        (hurewicz_cohomology_vanish (ZMod 2) (kanPathRBase B b₀) hq (Nat.lt_succ_self q)
          (fun j _ => kanPathSpaceR_pi_subsingleton B b₀ j))
    let τ := serreTransgression (kanPathProjR B b₀) b₀ le_rfl hB (kanLoopRBase B b₀) hL0
      (fun r hr hrq => ih r hrq hr) hq (n := q) (by omega)
    have hex : LinearMap.range (Mod2CapProduct.cohomologyMap (fiberSubcomplex (kanPathProjR B b₀) b₀).ι q) =
        LinearMap.ker τ :=
      serre_exact_at_fiber (kanPathProjR B b₀) b₀ le_rfl hB (kanLoopRBase B b₀) hL0
        (fun r hr hrq => ih r hrq hr) hq (n := q) (by omega)
    have h0 : ∀ u : Mod2CapProduct.Cohomology (fiberSubcomplex (kanPathProjR B b₀) b₀ : SSet.{0}) q, u = 0 := fun u => by
      have hu : u ∈ LinearMap.ker τ := by rw [LinearMap.mem_ker]; exact (hBcoh (q + 1) (by omega)).elim _ 0
      rw [← hex] at hu; rcases hu with ⟨w, rfl⟩; rw [hP0.elim w 0, map_zero]
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- If `X` is simply connected and `π_{j+2}(X)` is finite of odd order for all `j + 2 ≤ m`, then
the Postnikov stage `P_m X` is mod-2 acyclic (`H^q(P_m X; 𝔽₂) = 0` for all `q > 0`). -/
theorem postnikovStage_acyclic_of_odd_torsion {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (hX : ∀ j < 2, Subsingleton (kanPi X x₀ j)) (m : ℕ)
    (hodd : ∀ j, j + 2 ≤ m →
      Finite (Additive (kanPi X x₀ (j + 2))) ∧ Odd (Nat.card (Additive (kanPi X x₀ (j + 2))))) :
    ∀ q > 0, Subsingleton (Mod2CapProduct.Cohomology (postnikovStage X m) q) := by
  induction m with
  | zero =>
    intro q hq
    have hpi : ∀ j, Subsingleton (kanPi (postnikovStage X 0) (postnikovBase X 0 x₀) j) := fun j => by
      cases j with
      | zero => exact (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (le_refl 0))).subsingleton_congr.mp (hX 0 (by omega))
      | succ _ => exact postnikovStage_kanPi_subsingleton x₀ (Nat.zero_lt_succ _)
    exact (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) _ hq (Nat.lt_succ_self q) (fun j _ => hpi j))
  | succ m ih =>
    cases m with
    | zero =>
      intro q hq
      have hpi : ∀ j, Subsingleton (kanPi (postnikovStage X 1) (postnikovBase X 1 x₀) j) := fun j => by
        by_cases hj : j ≤ 1
        · exact (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ hj)).subsingleton_congr.mp (hX j (by omega))
        · exact postnikovStage_kanPi_subsingleton x₀ (by omega)
      exact (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
        (hurewicz_cohomology_vanish (ZMod 2) _ hq (Nat.lt_succ_self q) (fun j _ => hpi j))
    | succ m' =>
      intro q hq
      have hB : ∀ j < 2, Subsingleton (kanPi (postnikovStage X (m' + 1)) (postnikovBase X (m' + 1) x₀) j) :=
        fun j hj => (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (by omega))).subsingleton_congr.mp (hX j hj)
      have hF0 : Subsingleton (kanPi (postnikovFiber X (m' + 1) x₀) (postnikovFiberBase X (m' + 1) x₀) 0) :=
        postnikovFiber_kanPi_subsingleton x₀ (m' + 1) 0 (by omega)
      obtain ⟨_, ho⟩ := hodd m' le_rfl
      have hFcoh : ∀ r > 0, Subsingleton (Mod2CapProduct.Cohomology (postnikovFiber X (m' + 1) x₀ : SSet.{0}) r) :=
        fun r hr => (postnikovFiberSucc_mod2_equiv x₀ m' r).toEquiv.subsingleton_congr.mp
          (em_mod2_cohomology_vanish_of_odd_card (Additive (kanPi X x₀ (m' + 2))) ho (m' + 2) (by omega) r hr)
      have hbij := cohomology_iso_of_fiber_acyclic (postnikovStep X (m' + 1)) (postnikovBase X (m' + 1) x₀)
        hB (postnikovFiberBase X (m' + 1) x₀) hF0 hFcoh hq
      have hIH := ih (fun j hj => hodd j (Nat.le_succ_of_le hj)) q hq
      exact ⟨fun a b => by obtain ⟨u, rfl⟩ := hbij.2 a; obtain ⟨v, rfl⟩ := hbij.2 b; rw [hIH.elim u v]⟩

/-- **Lowest non-2-divisible homotopy detection (space level):** if `X` is a simply connected Kan
complex with finitely generated `π_{m+2}(X)` (`m + 2 ≤ N`) and `H^q(X; 𝔽₂) = 0` for `1 ≤ q ≤ N`,
then every `π_{m+2}(X)` (`m + 2 ≤ N`) is finite of odd order. -/
theorem odd_torsion_kanPi_of_mod2_vanish {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (hX : ∀ j < 2, Subsingleton (kanPi X x₀ j)) {N : ℕ}
    (hfg : ∀ m, m + 2 ≤ N → AddGroup.FG (Additive (kanPi X x₀ (m + 2))))
    (hcoh : ∀ q, 1 ≤ q → q ≤ N → Subsingleton (Mod2CapProduct.Cohomology X q)) :
    ∀ m, m + 2 ≤ N →
      Finite (Additive (kanPi X x₀ (m + 2))) ∧ Odd (Nat.card (Additive (kanPi X x₀ (m + 2)))) ∧
        ∃ r : ℕ, Odd r ∧ ∀ x : Additive (kanPi X x₀ (m + 2)), r • x = 0 := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmN
    let P := postnikovStage X (m + 1); let p := postnikovProj X (m + 1)
    let p₀ := postnikovBase X (m + 1) x₀
    let F := kanHofibR p p₀; let f₀ : F _⦋0⦌ := kanHofibRBase p (y₀ := p₀) rfl
    have _ : KanComplex F := kanHofibR_kanComplex p p₀
    have hPsc : ∀ j < 2, Subsingleton (kanPi P p₀ j) := fun j hj =>
      (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (by omega))).subsingleton_congr.mp (hX j hj)
    have hPacyc : ∀ q > 0, Subsingleton (Mod2CapProduct.Cohomology P q) :=
      postnikovStage_acyclic_of_odd_torsion x₀ hX (m + 1) fun j hj =>
        let h := ih j (by omega) (by omega); ⟨h.1, h.2.1⟩
    have hL0 : Subsingleton (kanPi (kanLoopSpaceR P p₀) (kanLoopRBase P p₀) 0) :=
      kanLoopSpaceR_connected p₀ (hPsc 1 (by omega))
    have hLacyc : ∀ q > 0, Subsingleton (Mod2CapProduct.Cohomology (kanLoopSpaceR P p₀) q) :=
      kanLoopSpaceR_cohomology_vanish_of_acyclic p₀ hPsc hPacyc
    have hFconn : ∀ j < m + 2, Subsingleton (kanPi F f₀ j) := fun j hj => by
      cases j with
      | zero => exact kanHofibR_connected p rfl (hX 0 (by omega)) hL0
      | succ j' =>
        have hconst : ∀ a : kanPi F f₀ (j' + 1), a = 1 := fun a => by
          have hp_a : kanPiMonoidHom p rfl j' (kanPiMonoidHom (kanHofibRProj p p₀) rfl j' a) = 1 :=
            (kanHofibR_exact_at_source p rfl j' _).mpr ⟨a, rfl⟩
          have hproj_a : kanPiMonoidHom (kanHofibRProj p p₀) rfl j' a = 1 :=
            (postnikovProj_kanPi_bijective x₀ (n := m + 1) (k := j' + 1) (by omega)).1
              (hp_a.trans (kanPiMonoidHom p (y₀ := p₀) rfl j').map_one.symm)
          obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib p rfl j' a).mp hproj_a
          by_cases hlt : j' + 2 ≤ m + 1
          · obtain ⟨u, hu⟩ := (postnikovProj_kanPi_bijective x₀ (n := m + 1) (k := j' + 2) hlt).2 y
            exact (kanHofibR_exact_at_target p rfl j' y).mpr ⟨u, hu⟩
          · have hsub : Subsingleton (kanPi P p₀ (j' + 2)) := postnikovStage_kanPi_subsingleton x₀ (by omega)
            rw [hsub.elim y 1]; exact (kanHofibRDelta p rfl j').map_one
        exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
    have hFpi_bij : Function.Bijective (kanPiMonoidHom (kanHofibRProj p p₀) (x₀ := f₀) (y₀ := x₀) rfl (m + 1)) := by
      refine ⟨(injective_iff_map_eq_one _).mpr fun a ha => ?_, fun x => ?_⟩
      · obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib p rfl (m + 1) a).mp ha
        have hsub : Subsingleton (kanPi P p₀ (m + 3)) := postnikovStage_kanPi_subsingleton x₀ (by omega)
        rw [hsub.elim y 1]; exact (kanHofibRDelta p rfl (m + 1)).map_one
      · have hsub : Subsingleton (kanPi P p₀ (m + 2)) := postnikovStage_kanPi_subsingleton x₀ (by omega)
        exact (kanHofibR_exact_at_source p rfl (m + 1) x).mp (hsub.elim _ 1)
    let iso := kanLoopRIsoHofibRFiber p (rfl : p.app (op ⦋0⦌) x₀ = p₀)
    let f₀H : (kanFiber (kanHofibRProj p p₀) x₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase P p₀)
    have hFH0 : Subsingleton (kanPi (kanFiber (kanHofibRProj p p₀) x₀) f₀H 0) :=
      kanPi_subsingleton_of_iso iso.symm
        (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _) hL0
    have hFH : ∀ q > 0, Subsingleton (Mod2CapProduct.Cohomology (kanFiber (kanHofibRProj p p₀) x₀ : SSet.{0}) q) :=
      fun q hq => (cohomologyEquivOfIso iso q).toEquiv.subsingleton_congr.mpr (hLacyc q hq)
    have hFcoh_bij := cohomology_iso_of_fiber_acyclic (kanHofibRProj p p₀) x₀ hX f₀H hFH0 hFH (k := m + 2) (by omega)
    have hFcoh0 : Subsingleton (Mod2CapProduct.Cohomology F (m + 2)) := ⟨fun a b => by
      obtain ⟨u, rfl⟩ := hFcoh_bij.2 a; obtain ⟨v, rfl⟩ := hFcoh_bij.2 b
      rw [(hcoh (m + 2) (by omega) hmN).elim u v]⟩
    have hhomF : Subsingleton (Additive (kanPi F f₀ (m + 2)) →+ ZMod 2) :=
      (hurewicz_mod2_equiv f₀ (m + 1) hFconn).toEquiv.subsingleton_congr.mp hFcoh0
    let ePi : Additive (kanPi F f₀ (m + 2)) ≃+ Additive (kanPi X x₀ (m + 2)) :=
      MulEquiv.toAdditive (MulEquiv.ofBijective _ hFpi_bij)
    have hhomX : Subsingleton (Additive (kanPi X x₀ (m + 2)) →+ ZMod 2) := ⟨fun φ ψ => by
      have h := hhomF.elim (φ.comp ePi.toAddMonoidHom) (ψ.comp ePi.toAddMonoidHom)
      refine AddMonoidHom.ext fun x => ?_
      simpa using congrArg (fun g : Additive (kanPi F f₀ (m + 2)) →+ ZMod 2 => g (ePi.symm x)) h⟩
    have : AddGroup.FG (Additive (kanPi X x₀ (m + 2))) := hfg m hmN
    exact odd_torsion_of_fg_and_hom_zmod2_zero hhomX

/-- **Mod-2 Whitehead Theorem (space level):** if `f : X ⟶ Y` between `(k - 1)`-connected
(`k ≥ 3`) Kan complexes with finitely generated homotopy groups induces an isomorphism on
`H^d(-; 𝔽₂)` for `1 ≤ d ≤ N + 1` (with `N + 1 < 2 * k - 1`), then `ker(f_*)` and `coker(f_*)`
are odd-order torsion in degrees `m + 2 ≤ N`. -/
theorem mod2_whitehead_space {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    {k N : ℕ} (hk : 3 ≤ k) (hX : ∀ j < k, Subsingleton (kanPi X x₀ j))
    (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j)) (hN : N + 1 < 2 * k - 1)
    (hfgX : ∀ m, m + 2 ≤ N → AddGroup.FG (Additive (kanPi X x₀ (m + 2))))
    (hfgY : ∀ m, m + 2 ≤ N + 1 → AddGroup.FG (Additive (kanPi Y y₀ (m + 2))))
    (hcoh : ∀ d, 1 ≤ d → d ≤ N + 1 → Function.Bijective (Mod2CapProduct.cohomologyMap f d)) :
    ∀ m, m + 2 ≤ N →
      (∀ x : Additive (kanPi X x₀ (m + 2)), (kanPiMonoidHom f hfx (m + 1)).toAdditive x = 0 →
        ∃ r : ℕ, Odd r ∧ r • x = 0) ∧
      (∀ y : Additive (kanPi Y y₀ (m + 2)), ∃ r : ℕ, Odd r ∧
        ∃ x : Additive (kanPi X x₀ (m + 2)), (kanPiMonoidHom f hfx (m + 1)).toAdditive x = r • y) := by
  let F := kanHofibR f y₀; let f₀ := kanHofibRBase f hfx
  have hF0 : Subsingleton (kanPi F f₀ 0) :=
    kanHofibR_connected f hfx (hX 0 (by omega)) (kanLoopSpaceR_connected y₀ (hY 1 (by omega)))
  have hF1 : Subsingleton (kanPi F f₀ 1) := ⟨fun a b => by
    have hconst : ∀ u : kanPi F f₀ 1, u = 1 := fun u => by
      obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib f hfx 0 u).mp ((hX 1 (by omega)).elim _ 1)
      rw [(hY 2 (by omega)).elim y 1, map_one]
    exact (hconst a).trans (hconst b).symm⟩
  have hFsc : ∀ j < 2, Subsingleton (kanPi F f₀ j) := fun j hj => by
    cases j with
    | zero => exact hF0
    | succ j' =>
      cases j' with
      | zero => exact hF1
      | succ _ => omega
  have hfgF : ∀ m, m + 2 ≤ N → AddGroup.FG (Additive (kanPi F f₀ (m + 2))) := fun m hmN => by
    have := hfgY (m + 1) (by omega); have := hfgX m hmN
    exact addGroup_fg_of_exact (kanHofibRDelta f hfx (m + 1)).toAdditive
      (kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := x₀) rfl (m + 1)).toAdditive
      (fun b => kanHofibR_exact_at_hofib f hfx (m + 1) (Additive.toMul b))
  have hFcoh : ∀ d, 1 ≤ d → d ≤ N → Subsingleton (Mod2CapProduct.Cohomology F d) :=
    kanHofibR_cohomology_vanish_of_cohomologyMap_bijective f hfx (by omega) hX hY hN
      (fun d _ hdN => (hcoh d (by omega) (by omega)).2) (fun d _ hdN => (hcoh d (by omega) hdN).1)
  have hFodd := odd_torsion_kanPi_of_mod2_vanish f₀ hFsc hfgF hFcoh
  intro m hmN; constructor
  · intro x hx
    obtain ⟨w, hw⟩ := (kanHofibR_exact_at_source f hfx (m + 1) (Additive.toMul x)).mp hx
    obtain ⟨_, _, r, hr, hr0⟩ := hFodd m hmN
    refine ⟨r, hr, ?_⟩
    have h1 : (kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := x₀) rfl (m + 1)).toAdditive (Additive.ofMul w) = x :=
      congrArg Additive.ofMul hw
    rw [← h1, ← map_nsmul, hr0 (Additive.ofMul w), map_zero]
  · intro y
    cases m with
    | zero =>
      obtain ⟨x, hx⟩ := (kanHofibR_exact_at_target f hfx 0 (Additive.toMul y)).mp (hF1.elim _ 1)
      exact ⟨1, odd_one, Additive.ofMul x, by rw [one_nsmul]; exact congrArg Additive.ofMul hx⟩
    | succ m' =>
      obtain ⟨_, _, r, hr, hr0⟩ := hFodd m' (by omega)
      have hδ0 : (kanHofibRDelta f hfx (m' + 1)).toAdditive (r • y) = 0 := by
        rw [map_nsmul]; exact hr0 _
      obtain ⟨x, hx⟩ := (kanHofibR_exact_at_target f hfx (m' + 1) (Additive.toMul (r • y))).mp hδ0
      exact ⟨r, hr, Additive.ofMul x, congrArg Additive.ofMul hx⟩

/-- **2-torsion injectivity/bijectivity corollary of `mod2_whitehead_space`:** if in addition
`π_{m+2}(X)` is 2-torsion, `f_*` is injective (and bijective when `π_{m+2}(Y)` is also 2-torsion). -/
theorem mod2_whitehead_two_torsion_inj {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    {k N : ℕ} (hk : 3 ≤ k) (hX : ∀ j < k, Subsingleton (kanPi X x₀ j))
    (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j)) (hN : N + 1 < 2 * k - 1)
    (hfgX : ∀ m, m + 2 ≤ N → AddGroup.FG (Additive (kanPi X x₀ (m + 2))))
    (hfgY : ∀ m, m + 2 ≤ N + 1 → AddGroup.FG (Additive (kanPi Y y₀ (m + 2))))
    (hcoh : ∀ d, 1 ≤ d → d ≤ N + 1 → Function.Bijective (Mod2CapProduct.cohomologyMap f d))
    {m : ℕ} (hmN : m + 2 ≤ N)
    (h2X : ∀ x : Additive (kanPi X x₀ (m + 2)), 2 • x = 0) :
    Function.Injective (kanPiMonoidHom f hfx (m + 1)).toAdditive ∧
    ((∀ y : Additive (kanPi Y y₀ (m + 2)), 2 • y = 0) →
      Function.Bijective (kanPiMonoidHom f hfx (m + 1)).toAdditive) := by
  have hw := mod2_whitehead_space f hfx hk hX hY hN hfgX hfgY hcoh m hmN
  have hodd_id : ∀ {G : Type} [AddCommGroup G] (_ : ∀ u : G, 2 • u = 0) {r : ℕ}, Odd r → ∀ u : G,
      r • u = u := fun {_} _ h2 {_} hr u => by
    obtain ⟨t, rfl⟩ := hr
    rw [add_nsmul, mul_nsmul', h2 (t • u), zero_add, one_nsmul]
  have hinj : Function.Injective (kanPiMonoidHom f hfx (m + 1)).toAdditive :=
    (injective_iff_map_eq_zero _).mpr fun x hx => by
      obtain ⟨r, hr, hr0⟩ := hw.1 x hx; rw [hodd_id h2X hr x] at hr0; exact hr0
  exact ⟨hinj, fun h2Y => ⟨hinj, fun y => by
    obtain ⟨r, hr, x, hx⟩ := hw.2 y; rw [hodd_id h2Y hr y] at hx; exact ⟨x, hx⟩⟩⟩

private lemma reducedToAbs_surjective_of_pos (X : SSet.{0}) (x₀ : X _⦋0⦌) {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (reducedToAbs X x₀ m) := fun u => by
  obtain ⟨c, hc⟩ := (normCohomologyEquiv X m).surjective ((ssetCohomologyEquiv X m).symm u)
  refine Quotient.inductionOn' c (fun α hα => ?_) hc
  have hdeg : KanLoop.constSimplex X x₀ ⦋m⦌ ∈ X.degenerate m := ⟨0, by omega, toZero ⦋m⦌, x₀, rfl⟩
  have hcoc_mod2 : Mod2CapProduct.coboundary X m α.1.1 = 0 := congrArg Subtype.val α.2
  have hcoc : α.1.1 ∈ SimplicialOrderFaces.Cocycle (ofSSet X) m := by
    change SimplicialOrderFaces.coboundary (ssetToFaceComplex X) m α.1.1 = 0
    rw [coboundary_sset_eq]; exact hcoc_mod2
  refine ⟨reducedCohomologyMk X x₀ m ⟨α.1.1, α.1.2 _ hdeg, hcoc⟩, ?_⟩
  rw [reducedToAbs_mk]
  have h1 := congrArg (ssetCohomologyEquiv X m) hα
  rwa [LinearEquiv.apply_symm_apply] at h1

private lemma invLimit_eval_surj (r : ℕ) :
    ∀ {M : ℕ → Type} (step : ∀ n, M (n + 1) → M n),
      (∀ n ≥ r, Function.Bijective (step n)) → ∀ y : M r,
        ∃ f : ∀ n, M n, (∀ n, step n (f (n + 1)) = f n) ∧ f r = y := by
  induction r with
  | zero =>
    intro M step hbij y
    let f : ∀ n, M n := Nat.rec y (fun n acc => (Equiv.ofBijective (step n) (hbij n (Nat.zero_le n))).symm acc)
    exact ⟨f, fun n => (Equiv.ofBijective (step n) (hbij n (Nat.zero_le n))).apply_symm_apply _, rfl⟩
  | succ r ih =>
    intro M step hbij y
    obtain ⟨f', hf', hy'⟩ := ih (M := fun n => M (n + 1)) (fun n => step (n + 1))
      (fun n hn => hbij (n + 1) (Nat.succ_le_succ hn)) y
    let f : ∀ n, M n := fun n => Nat.casesOn (motive := fun n => M n) n (step 0 (f' 0)) f'
    exact ⟨f, fun n => Nat.casesOn (motive := fun n => step n (f (n + 1)) = f n) n rfl hf', hy'⟩

/-- **Mod-2 Whitehead Theorem (connective `KanSpectrum` level):** if `E` is a connective
finite-type `KanSpectrum` whose cohomology inverse system stabilizes and satisfies
`H^d(E; 𝔽₂) = 0` for all `d ≤ N`, then every element of `π_m^s(E)` (`0 ≤ m ≤ N`) has odd order. -/
theorem mod2_whitehead_spectrum (E : KanSpectrum) {N : ℕ}
    (hconn : ∀ n j, j < n → Subsingleton (kanPi (E.space n) (E.base n) j))
    (hfg : ∀ n m, m + 2 ≤ N + n → AddGroup.FG (Additive (kanPi (E.space n) (E.base n) (m + 2))))
    (hstab : ∃ R₀, ∀ r ≥ R₀, ∀ d ≤ N,
      Function.Bijective (seqLoopCohStep E.space E.base E.structMap E.structMap_base d r))
    (hcoh : ∀ d ≤ N, Subsingleton ((kanSpectrumMod2Cohomology E).carrier d)) :
    ∀ (m : ℕ), m ≤ N → ∀ x : kanStableHomotopyGroup E (m : ℤ),
      ∃ r : ℕ, Odd r ∧ (r : ℤ) • x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hstab
  intro m hmN x
  refine Quotient.inductionOn x fun ⟨r₀, a⟩ => ?_
  let r := max r₀ (max R₀ 2)
  let n := kanStableShift (m : ℤ) + r
  let deg := kanStableDeg (m : ℤ) - 2 + r
  have hn2 : 2 ≤ n := by omega
  have hnR : R₀ ≤ n := by omega
  have hdeg_eq : deg + 2 = m + n := by unfold deg n kanStableDeg kanStableShift; omega
  have hcoh_n : ∀ q, 1 ≤ q → q ≤ N + n → Subsingleton (Mod2CapProduct.Cohomology (E.space n) q) := fun q hq1 hqN => by
    by_cases hqn : q < n
    · exact (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
        (hurewicz_cohomology_vanish (ZMod 2) (E.base n) hq1 hqn (hconn n))
    · have hdN : q - n ≤ N := by omega
      have hred0 : Subsingleton (ReducedCohomology (E.space n) (E.base n) ((q - n) + n)) := ⟨fun u v => by
        obtain ⟨fu, hfu, rfl⟩ := invLimit_eval_surj n
          (M := fun k => ReducedCohomology (E.space k) (E.base k) ((q - n) + k))
          (fun k => seqLoopCohStep E.space E.base E.structMap E.structMap_base (q - n) k)
          (fun k hk => hR₀ k (by omega) (q - n) hdN) u
        obtain ⟨fv, hfv, rfl⟩ := invLimit_eval_surj n
          (M := fun k => ReducedCohomology (E.space k) (E.base k) ((q - n) + k))
          (fun k => seqLoopCohStep E.space E.base E.structMap E.structMap_base (q - n) k)
          (fun k hk => hR₀ k (by omega) (q - n) hdN) v
        exact congrArg (fun c : (kanSpectrumMod2Cohomology E).carrier (q - n) => c.1 n)
          ((hcoh (q - n) hdN).elim ⟨fu, hfu⟩ ⟨fv, hfv⟩)⟩
      have hred0' : Subsingleton (ReducedCohomology (E.space n) (E.base n) q) := by
        rwa [Nat.sub_add_cancel (by omega)] at hred0
      have hss0 : Subsingleton (SimplicialOrderFaces.Cohomology (ofSSet (E.space n)) q) := ⟨fun u v => by
        obtain ⟨u', rfl⟩ := reducedToAbs_surjective_of_pos (E.space n) (E.base n) hq1 u
        obtain ⟨v', rfl⟩ := reducedToAbs_surjective_of_pos (E.space n) (E.base n) hq1 v
        rw [hred0'.elim u' v']⟩
      exact (ssetCohomologyEquiv (E.space n) q).toEquiv.subsingleton_congr.mpr hss0
  obtain ⟨_, _, s, hsodd, hs0⟩ :=
    odd_torsion_kanPi_of_mod2_vanish (E.base n) (fun j hj => hconn n j (by omega)) (hfg n) hcoh_n
      deg (by omega)
  refine ⟨s, hsodd, ?_⟩
  let a' : kanLevelGroup E (m : ℤ) r := iterStepTo (kanStepHom E (m : ℤ)) (le_max_left r₀ _) a
  have hx_eq : KanSeqColimit.of (kanStepHom E (m : ℤ)) r a' =
      KanSeqColimit.of (kanStepHom E (m : ℤ)) r₀ a := KanSeqColimit.of_iterStepTo _ _ _
  change (s : ℤ) • KanSeqColimit.of (kanStepHom E (m : ℤ)) r₀ a = 0
  rw [← hx_eq, natCast_zsmul, ← map_nsmul, hs0 a', map_zero]

/-! ### 3. Concrete Non-Vacuous Sanity Checks -/

/-- Concrete sanity checks:
1. `K(ℤ/3, 2)` has nontrivial `π_2 ≃ ℤ/3` (order 3, odd) and vanishing `H^q(K(ℤ/3, 2); 𝔽₂) = 0` (`q > 0`).
2. `mod2_whitehead_spectrum` applies to `pointKanSpectrum`. -/
theorem mod2Whitehead_sanity :
    (Nontrivial (kanPi (simplicialEM (ZMod 3) 2) (simplicialEMBase (ZMod 3) 2) 2) ∧
      ∀ q > 0, Subsingleton (Mod2CapProduct.Cohomology (simplicialEM (ZMod 3) 2) q)) ∧
    (∀ (m : ℕ), m ≤ 2 → ∀ x : kanStableHomotopyGroup pointKanSpectrum (m : ℤ),
      ∃ r : ℕ, Odd r ∧ (r : ℤ) • x = 0) := by
  refine ⟨⟨?_, em_mod2_cohomology_vanish_of_odd_card (ZMod 3)
      (by rw [Nat.card_eq_fintype_card, ZMod.card]; exact ⟨1, rfl⟩) 2 (by omega)⟩, ?_⟩
  · let e := kanPi_simplicialEM_self_succ (ZMod 3) 1
    exact ⟨Additive.toMul (e.symm 0), Additive.toMul (e.symm 1), fun h =>
      (by decide : (0 : ZMod 3) ≠ 1) (e.symm.injective (congrArg Additive.ofMul h))⟩
  · have hpi : ∀ n j, Subsingleton (kanPi (pointKanSpectrum.space n) (pointKanSpectrum.base n) j) := fun n j => ⟨fun a b => by
      dsimp only [kanPi] at a b; obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨t, rfl⟩ := Quot.exists_rep b
      congr 1; apply RelativeMorphism.ext; ext q _; apply Subtype.ext; funext _; exact Subsingleton.elim _ _⟩
    have hred : ∀ n q, Subsingleton (ReducedCohomology (pointKanSpectrum.space n) (pointKanSpectrum.base n) q) := fun n q => ⟨fun a b =>
      Submodule.Quotient.induction_on _ a fun α => Submodule.Quotient.induction_on _ b fun β =>
        congrArg (reducedCohomologyMk _ _ q) (Subtype.ext (funext fun σ => by
          have hσ : σ = KanLoop.constSimplex (pointKanSpectrum.space n) (pointKanSpectrum.base n) ⦋q⦌ :=
            Subtype.ext (funext fun _ => Subsingleton.elim _ _)
          rw [hσ, α.2.1, β.2.1]))⟩
    exact mod2_whitehead_spectrum pointKanSpectrum (N := 2) (fun n j _ => hpi n j)
      (fun n m _ => by have := hpi n (m + 2); exact AddGroup.fg_of_finite)
      ⟨0, fun r _ d _ => ⟨fun _ _ _ => (hred (r + 1) _).elim _ _, fun y => ⟨0, (hred r _).elim _ y⟩⟩⟩
      (fun d _ => ⟨fun a b => Subtype.ext (funext fun n => (hred n _).elim _ _)⟩)

end GeneralWhitehead

end SymmetryPhysics.Topology.GeometricBordism.Mod2Whitehead
