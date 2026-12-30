/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.LoopScreening
import SymmetryPhysics.LatticeGauge.Grassmann.MatthewsSalam

/-!
# Grassmann `ℓ¹` Norm, Paired-Variable Berezin Fubini & `SU(N)` Haar Orthogonality

Provides the Grassmann analysis and `SU(N)` Haar-integration tools for the fixed-coupling bare
Wilson-loop perimeter-law lower bound in 4D `SU(N)` (`N ≥ 3`) dynamical Wilson-fermion Lattice QCD:

1. **Grassmann `ℓ¹` Norm & Berezin Bound (`grassmannL1Norm`, `grassmannL1Norm_mul_le`,
   `norm_berezinInt_mul_gExp_mass_le`):**
   Submultiplicative coefficientwise `ℓ¹` norm bounding `gExp a - 1`, `gExp a - 1 - a`, and
   `‖berezinInt (a * gExp (∑ i, ψ̄_i ψ_i))‖ ≤ ‖a‖₁`.
2. **Coefficientwise Conjugation & Sign-Free Paired-Variable Fubini (`gConj`, `pairPerm`,
   `berezinInt_pairPerm`, `berezinInt_split_equiv`):**
   Exact antilinear conjugation automorphism `gConj` and sign-free Berezin Fubini across any
   paired-fermion partition `Fin n ≃ Fin n₁ ⊕ Fin n₂`.
3. **`SU(N)` Haar Orthogonality (`suNHaar_entry_mul_inv_entry`, `suNHaar_entry_mul_entry_eq_zero`):**
   Exact Weingarten/Schur orthogonality `∫ U_{ab} (U⁻¹)_{cd} dU = (1/N) δ_{ad} δ_{bc}` (`N ≥ 2`)
   and `ℤ_N`-center vanishing `∫ U_{ab} U_{cd} dU = 0` (`N ≥ 3`).
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.Lie MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Grassmann `ℓ¹` Norm & Berezin Integral Bound -/

section GrassmannL1

/-- Coefficientwise `ℓ¹` norm on `Grassmann m`. -/
def grassmannL1Norm {m : ℕ} (a : Grassmann m) : ℝ := ∑ S : Finset (Fin m), ‖a S‖

lemma grassmannL1Norm_nonneg {m : ℕ} (a : Grassmann m) : 0 ≤ grassmannL1Norm a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma grassmannL1Norm_zero (m : ℕ) : grassmannL1Norm (0 : Grassmann m) = 0 := by
  simp [grassmannL1Norm]

lemma grassmannL1Norm_one (m : ℕ) : grassmannL1Norm (1 : Grassmann m) = 1 := by
  unfold grassmannL1Norm
  rw [Finset.sum_eq_single (∅ : Finset (Fin m)) (fun S _ hS => by simp [one_apply, hS])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [one_apply]

lemma grassmannL1Norm_monomial {m : ℕ} (S : Finset (Fin m)) : grassmannL1Norm (monomial S) = 1 := by
  unfold grassmannL1Norm
  rw [Finset.sum_eq_single S (fun T _ hT => by simp [monomial_apply, hT])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [monomial_apply]

lemma grassmannL1Norm_gen {m : ℕ} (i : Fin m) : grassmannL1Norm (gen i) = 1 :=
  grassmannL1Norm_monomial {i}

lemma grassmannL1Norm_smul {m : ℕ} (c : ℂ) (a : Grassmann m) :
    grassmannL1Norm (c • a) = ‖c‖ * grassmannL1Norm a := by
  simp only [grassmannL1Norm, smul_apply, norm_mul, Finset.mul_sum]

lemma grassmannL1Norm_add_le {m : ℕ} (a b : Grassmann m) :
    grassmannL1Norm (a + b) ≤ grassmannL1Norm a + grassmannL1Norm b := by
  unfold grassmannL1Norm; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun S _ => norm_add_le (a S) (b S)

lemma grassmannL1Norm_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Grassmann m) :
    grassmannL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, grassmannL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grassmannL1Norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (grassmannL1Norm_add_le _ _).trans (add_le_add_right ih _)

/-- Submultiplicativity of the Grassmann `ℓ¹` norm: `‖a * b‖₁ ≤ ‖a‖₁ * ‖b‖₁`. -/
theorem grassmannL1Norm_mul_le {m : ℕ} (a b : Grassmann m) :
    grassmannL1Norm (a * b) ≤ grassmannL1Norm a * grassmannL1Norm b := by
  unfold grassmannL1Norm
  calc ∑ U : Finset (Fin m), ‖(a * b) U‖
      ≤ ∑ U : Finset (Fin m), ∑ S ∈ U.powerset, ‖a S‖ * ‖b (U \ S)‖ := Finset.sum_le_sum fun U _ => by
        rw [mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        rw [norm_mul, norm_mul, show ‖wedgeSign S (U \ S)‖ = 1 by unfold wedgeSign; rw [norm_pow]; simp, one_mul]
    _ ≤ ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), ‖a S‖ * ‖b T‖ := by
        rw [Finset.sum_sigma']
        let dom : Finset (Σ _ : Finset (Fin m), Finset (Fin m)) :=
          (Finset.univ : Finset (Finset (Fin m))).sigma Finset.powerset
        let f : (Σ _ : Finset (Fin m), Finset (Fin m)) → Finset (Fin m) × Finset (Fin m) :=
          fun p => (p.2, p.1 \ p.2)
        have hinj : Set.InjOn f (dom : Set (Σ _ : Finset (Fin m), Finset (Fin m))) := fun p₁ hp₁ p₂ hp₂ hEq => by
          have h1 : p₁.2 ⊆ p₁.1 := Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)).2
          have h2 : p₂.2 ⊆ p₂.1 := Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)).2
          have hS : p₁.2 = p₂.2 := congrArg Prod.fst hEq
          have hT : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg Prod.snd hEq
          have hU : p₁.1 = p₂.1 := by
            rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hT, hS]
          exact Sigma.ext hU (heq_of_eq hS)
        change ∑ p ∈ dom, ‖a (f p).1‖ * ‖b (f p).2‖ ≤ _
        rw [← Finset.sum_image (f := fun q : Finset (Fin m) × Finset (Fin m) => ‖a q.1‖ * ‖b q.2‖) hinj]
        rw [← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = (∑ S : Finset (Fin m), ‖a S‖) * (∑ T : Finset (Fin m), ‖b T‖) := (Finset.sum_mul_sum _ _ _ _).symm

lemma grassmannL1Norm_pow_le {m : ℕ} (a : Grassmann m) :
    ∀ k : ℕ, grassmannL1Norm (a ^ k) ≤ grassmannL1Norm a ^ k
  | 0 => by rw [pow_zero, pow_zero, grassmannL1Norm_one]
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact (grassmannL1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (grassmannL1Norm_pow_le a k) (grassmannL1Norm_nonneg a))

private lemma geom_range_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (k : ℕ) :
    ∑ j ∈ Finset.range k, q ^ j ≤ 2 := by
  have h1 : ∑ j ∈ Finset.range k, q ^ j = (1 - q ^ k) / (1 - q) := by
    rw [geom_sum_eq (by linarith : q ≠ 1)]
    have hne : q - 1 ≠ 0 := by linarith
    have hne' : 1 - q ≠ 0 := by linarith
    field_simp [hne, hne']; ring
  rw [h1, div_le_iff₀ (by linarith : 0 < 1 - q)]
  nlinarith [pow_nonneg hq0 k]

lemma grassmannL1Norm_gExp_sub_one_le {m : ℕ} {a : Grassmann m} (ha : grassmannL1Norm a ≤ 1 / 2) :
    grassmannL1Norm (gExp a - 1) ≤ 2 * grassmannL1Norm a := by
  have hdef : gExp a - 1 = ∑ k ∈ Finset.Ico 1 (m + 1), (((k.factorial : ℂ)⁻¹) • a ^ k) := by
    unfold gExp; rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]; simp
  rw [hdef]
  calc grassmannL1Norm (∑ k ∈ Finset.Ico 1 (m + 1), (((k.factorial : ℂ)⁻¹) • a ^ k))
      ≤ ∑ k ∈ Finset.Ico 1 (m + 1), grassmannL1Norm (((k.factorial : ℂ)⁻¹) • a ^ k) := grassmannL1Norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico 1 (m + 1), grassmannL1Norm a ^ k := Finset.sum_le_sum fun k _ => by
        rw [grassmannL1Norm_smul, norm_inv, Complex.norm_natCast]
        have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        exact (mul_le_mul (inv_le_one_of_one_le₀ hf1) (grassmannL1Norm_pow_le a k) (grassmannL1Norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = grassmannL1Norm a * ∑ j ∈ Finset.range m, grassmannL1Norm a ^ j := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun j _ => j + 1)
          (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by simp at hj; omega⟩)
          (fun _ _ _ _ h => by omega) (fun k hk => ⟨k - 1, by simp at hk ⊢; omega, by simp at hk; omega⟩)
          (fun j _ => by rw [pow_succ'])).symm
    _ ≤ grassmannL1Norm a * 2 := mul_le_mul_of_nonneg_left (geom_range_le_two (grassmannL1Norm_nonneg a) ha m) (grassmannL1Norm_nonneg a)
    _ = 2 * grassmannL1Norm a := by ring

lemma grassmannL1Norm_gExp_sub_one_sub_le {m : ℕ} {a : Grassmann m} (ha0 : a ∅ = 0)
    (ha : grassmannL1Norm a ≤ 1 / 2) :
    grassmannL1Norm (gExp a - 1 - a) ≤ 2 * grassmannL1Norm a ^ 2 := by
  by_cases hm : m = 0
  · subst hm
    have hzero : a = 0 := grassmann_ext fun S => by
      have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun x => x.elim0
      rw [hSe, ha0]; rfl
    subst hzero; unfold gExp; simp [grassmannL1Norm_zero]
  · have hdef : gExp a - 1 - a = ∑ k ∈ Finset.Ico 2 (m + 1), (((k.factorial : ℂ)⁻¹) • a ^ k) := by
      unfold gExp
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1)]
      simp
    rw [hdef]
    calc grassmannL1Norm (∑ k ∈ Finset.Ico 2 (m + 1), (((k.factorial : ℂ)⁻¹) • a ^ k))
        ≤ ∑ k ∈ Finset.Ico 2 (m + 1), grassmannL1Norm (((k.factorial : ℂ)⁻¹) • a ^ k) := grassmannL1Norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 2 (m + 1), grassmannL1Norm a ^ k := Finset.sum_le_sum fun k _ => by
          rw [grassmannL1Norm_smul, norm_inv, Complex.norm_natCast]
          have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          exact (mul_le_mul (inv_le_one_of_one_le₀ hf1) (grassmannL1Norm_pow_le a k) (grassmannL1Norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = grassmannL1Norm a ^ 2 * ∑ j ∈ Finset.range (m - 1), grassmannL1Norm a ^ j := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun j _ => j + 2)
            (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by simp at hj; omega⟩)
            (fun _ _ _ _ h => by omega) (fun k hk => ⟨k - 2, by simp at hk ⊢; omega, by simp at hk; omega⟩)
            (fun j _ => by rw [pow_add, mul_comm])).symm
      _ ≤ grassmannL1Norm a ^ 2 * 2 := mul_le_mul_of_nonneg_left (geom_range_le_two (grassmannL1Norm_nonneg a) ha (m - 1)) (sq_nonneg _)
      _ = 2 * grassmannL1Norm a ^ 2 := by ring

/-- Exact Berezin-integral bound `‖berezinInt (a * gExp (∑ i, ψ̄_i ψ_i))‖ ≤ ‖a‖₁`. -/
theorem norm_berezinInt_mul_gExp_mass_le {n : ℕ} (a : Grassmann (2 * n)) :
    ‖berezinInt (a * gExp (∑ i : Fin n, psiBar i * psi i))‖ ≤ grassmannL1Norm a := by
  have hmass_coeff : ∀ T : Finset (Fin (2 * n)), ‖(gExp (∑ i : Fin n, psiBar i * psi i)) T‖ ≤ 1 := by
    have hprod : gExp (∑ i : Fin n, psiBar i * psi i) =
        ∑ I : Finset (Fin n), monomial (I.biUnion fun i => ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n)))) := by
      rw [gExp_sum_even (fun i => psiBar i * psi i) (fun i => ⟨isEven_psiBar_mul_psi i i, psiBar_mul_psi_empty i i⟩)]
      have h1 : finProd (fun i : Fin n => gExp (psiBar i * psi i)) =
          finProd (fun i : Fin n => 1 + psiBar i * psi i) := by
        congr 1; funext i; refine gExp_of_sq_zero ?_
        calc (psiBar i * psi i) * (psiBar i * psi i) = psiBar i * ((psi i * psiBar i) * psi i) := by simp [mul_assoc]
          _ = psiBar i * ((-(psiBar i * psi i)) * psi i) := by rw [psi_mul_psiBar_eq_neg]
          _ = 0 := by rw [neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, psiBar_mul_self, zero_mul, zero_mul, neg_zero]
      rw [h1, finProd_one_add]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hpair : ∀ i : Fin n, psiBar i * psi i = monomial ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n))) := fun i => by
        rw [psiBar, psi, gen, gen, monomial_mul_monomial]
        have hlt : psiBarIdx i < psiIdx i := by simp [psiBarIdx, psiIdx]
        have hdisj : Disjoint ({psiBarIdx i} : Finset (Fin (2 * n))) {psiIdx i} := Finset.disjoint_singleton.mpr hlt.ne
        have hinv : invCount ({psiBarIdx i} : Finset (Fin (2 * n))) {psiIdx i} = 0 := by
          simp [invCount, Finset.filter_singleton, not_lt.mpr hlt.le]
        rw [if_pos hdisj, wedgeSign, hinv, pow_zero, one_smul]; rfl
      have hflat : ∀ (L : List (Fin n)), L.Pairwise (· < ·) →
          (L.map fun i => psiBar i * psi i).prod =
            monomial (L.toFinset.biUnion fun i => ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n)))) := by
        intro L; induction L with
        | nil => intro _; simp [monomial_empty]
        | cons i t ih =>
          intro hlt; rw [List.pairwise_cons] at hlt
          rw [List.map_cons, List.prod_cons, ih hlt.2, hpair i, monomial_mul_monomial]
          have hdisj : Disjoint ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n)))
              (t.toFinset.biUnion fun j => {psiBarIdx j, psiIdx j}) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_biUnion.mp hx2 with ⟨j, hj, hxj⟩
            have hij : i < j := hlt.1 j (List.mem_toFinset.mp hj)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hxj
            rcases hx1 with rfl | rfl <;> rcases hxj with h | h <;>
              (have := congrArg Fin.val h; simp [psiBarIdx, psiIdx] at this; omega)
          have hinv : invCount ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n)))
              (t.toFinset.biUnion fun j => {psiBarIdx j, psiIdx j}) = 0 := by
            unfold invCount; refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro y hy
            rcases Finset.mem_biUnion.mp hy with ⟨j, hj, hyj⟩
            have hij : i < j := hlt.1 j (List.mem_toFinset.mp hj)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hyj
            rcases hx with rfl | rfl <;> rcases hyj with rfl | rfl <;>
              (simp [psiBarIdx, psiIdx]; omega)
          rw [if_pos hdisj, wedgeSign, hinv, pow_zero, one_smul]; congr 1
          rw [List.toFinset_cons, Finset.biUnion_insert]
      have hsort_lt : (I.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((I.pairwise_sort (· ≤ ·)).and (I.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
      have htoFinset : (I.sort (· ≤ ·)).toFinset = I := by ext x; simp
      simpa only [htoFinset] using hflat (I.sort (· ≤ ·)) hsort_lt
    intro T; rw [hprod, Grassmann.sum_apply]
    have hinj : Function.Injective (fun I : Finset (Fin n) => I.biUnion fun i => ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n)))) := by
      intro I₁ I₂ hEq; ext i
      have hmem : ∀ I : Finset (Fin n), psiBarIdx i ∈ (I.biUnion fun j => ({psiBarIdx j, psiIdx j} : Finset (Fin (2 * n)))) ↔ i ∈ I := fun I => by
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨j, hj, h⟩ => by rcases h with h | h <;> (have := congrArg Fin.val h; simp [psiBarIdx, psiIdx] at this; try omega); exact (Fin.ext (by omega) : j = i) ▸ hj,
          fun hi => ⟨i, hi, Or.inl rfl⟩⟩
      have hEq' : (I₁.biUnion fun j => ({psiBarIdx j, psiIdx j} : Finset (Fin (2 * n)))) =
          (I₂.biUnion fun j => ({psiBarIdx j, psiIdx j} : Finset (Fin (2 * n)))) := hEq
      rw [← hmem I₁, hEq', hmem I₂]
    by_cases hex : ∃ I : Finset (Fin n), (I.biUnion fun i => ({psiBarIdx i, psiIdx i} : Finset (Fin (2 * n)))) = T
    · rcases hex with ⟨I₀, rfl⟩
      rw [Finset.sum_eq_single I₀ (fun I _ hI => by rw [monomial_apply, if_neg (fun h => hI (hinj h.symm))])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [monomial_apply]
    · rw [Finset.sum_eq_zero fun I _ => by rw [monomial_apply, if_neg (fun h => hex ⟨I, h.symm⟩)], norm_zero]
      exact zero_le_one
  rw [berezinInt_apply, mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powerset,
        ‖wedgeSign S (Finset.univ \ S) * a S * (gExp (∑ i : Fin n, psiBar i * psi i)) (Finset.univ \ S)‖
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powerset, ‖a S‖ := Finset.sum_le_sum fun S _ => by
        rw [norm_mul, norm_mul, show ‖wedgeSign S (Finset.univ \ S)‖ = 1 by unfold wedgeSign; rw [norm_pow]; simp, one_mul]
        exact (mul_le_mul_of_nonneg_left (hmass_coeff _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = grassmannL1Norm a := by unfold grassmannL1Norm; rw [Finset.powerset_univ]

end GrassmannL1

/-! ### 2. Coefficientwise Conjugation & Sign-Free Paired-Variable Berezin Fubini -/

section GrassmannConjAndFubini

/-- Coefficientwise complex conjugation on `Grassmann m`. -/
def gConj {m : ℕ} (a : Grassmann m) : Grassmann m := fun S => star (a S)

lemma gConj_add {m : ℕ} (a b : Grassmann m) : gConj (a + b) = gConj a + gConj b :=
  grassmann_ext fun S => by simp [gConj]

lemma gConj_smul {m : ℕ} (c : ℂ) (a : Grassmann m) : gConj (c • a) = star c • gConj a :=
  grassmann_ext fun S => by simp [gConj, star_mul']

lemma gConj_one {m : ℕ} : gConj (1 : Grassmann m) = 1 :=
  grassmann_ext fun S => by by_cases h : S = ∅ <;> simp [gConj, one_apply, h]

lemma gConj_gen {m : ℕ} (i : Fin m) : gConj (gen i) = gen i :=
  grassmann_ext fun S => by by_cases h : S = {i} <;> simp [gConj, gen, monomial_apply, h]

lemma gConj_mul {m : ℕ} (a b : Grassmann m) : gConj (a * b) = gConj a * gConj b :=
  grassmann_ext fun U => by
    simp only [gConj, mul_apply, star_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hw : star (wedgeSign S (U \ S)) = wedgeSign S (U \ S) := by
      unfold wedgeSign; rw [star_pow, star_neg, star_one]
    rw [star_mul', star_mul', hw]

lemma gConj_pow {m : ℕ} (a : Grassmann m) : ∀ k : ℕ, gConj (a ^ k) = gConj a ^ k
  | 0 => by rw [pow_zero, pow_zero, gConj_one]
  | k + 1 => by rw [pow_succ, pow_succ, gConj_mul, gConj_pow a k]

lemma gConj_gExp {m : ℕ} (a : Grassmann m) : gConj (gExp a) = gExp (gConj a) := by
  unfold gExp; apply grassmann_ext; intro S; simp only [gConj, Grassmann.sum_apply, smul_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul', star_inv₀, Complex.star_def, map_natCast, ← gConj_pow]
  rfl

lemma berezinInt_gConj {m : ℕ} (a : Grassmann m) : berezinInt (gConj a) = star (berezinInt a) := rfl

/-- Paired-variable Grassmann permutation automorphism `ψ̄_i ↦ ψ̄_{σ i}`, `ψ_i ↦ ψ_{σ i}`. -/
def pairPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Grassmann (2 * n) →ₐ[ℂ] Grassmann (2 * n) :=
  evalOdd (fun r : Fin (2 * n) =>
    if r.1 % 2 = 0 then psiBar (σ ⟨r.1 / 2, by omega⟩) else psi (σ ⟨r.1 / 2, by omega⟩))
    (fun r => by split_ifs <;> [exact psiBar_mul_self _; exact psi_mul_self _])
    (fun r s => by split_ifs <;> exact gen_mul_comm _ _)

lemma pairPerm_psiBar {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pairPerm σ (psiBar i) = psiBar (σ i) := by
  simp only [pairPerm, psiBar, evalOdd_gen, psiBarIdx]
  have hmod : (2 * i.1) % 2 = 0 := by omega
  have hfin : (⟨2 * i.1 / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [if_pos hmod, hfin]

lemma pairPerm_psi {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pairPerm σ (psi i) = psi (σ i) := by
  simp only [pairPerm, psi, evalOdd_gen, psiIdx]
  have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  have hfin : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [if_neg hmod, hfin]

/-- Every paired-variable permutation preserves `berezinInt` with exact sign `+1`. -/
theorem berezinInt_pairPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Grassmann (2 * n)) :
    berezinInt (pairPerm σ a) = berezinInt a := by
  have htop : pairPerm σ (monomial Finset.univ) = monomial Finset.univ := by
    rw [← finProd_psiBar_mul_psi]
    have hmap_fp : ∀ (f : Fin n → Grassmann (2 * n)),
        pairPerm σ (finProd f) = finProd (fun i => pairPerm σ (f i)) := fun f => by
      simp only [finProd, map_list_prod, List.map_map]; rfl
    rw [hmap_fp]
    have h1 : finProd (fun i : Fin n => pairPerm σ (psiBar i * psi i)) =
        finProd (fun i : Fin n => psiBar (σ i) * psi (σ i)) := by
      congr 1; funext i; rw [map_mul, pairPerm_psiBar, pairPerm_psi]
    rw [h1]
    have hperm : ((List.finRange n).map (fun i => psiBar (σ i) * psi (σ i))).Perm
        ((List.finRange n).map (fun i => psiBar i * psi i)) := by
      have hp : ((List.finRange n).map σ).Perm (List.finRange n) := by
        rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n)]
        intro x; simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm x, σ.apply_symm_apply x⟩
      have hmp := hp.map (fun i : Fin n => psiBar i * psi i)
      rwa [List.map_map] at hmp
    have hpw : List.Pairwise Commute ((List.finRange n).map (fun i => psiBar (σ i) * psi (σ i))) :=
      List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ =>
        (isEven_psiBar_mul_psi _ _).commute _)
    exact hperm.prod_eq' hpw
  have hmono : ∀ S : Finset (Fin (2 * n)), S ≠ Finset.univ → berezinInt (pairPerm σ (monomial S)) = 0 := fun S hS => by
    rw [pairPerm, evalOdd_monomial]
    have hdeg : HasMaxDeg S.card (((S.sort (· ≤ ·)).map fun r : Fin (2 * n) =>
        if r.1 % 2 = 0 then psiBar (σ ⟨r.1 / 2, by omega⟩) else psi (σ ⟨r.1 / 2, by omega⟩)).prod) := by
      have hL : ∀ (L : List (Fin (2 * n))),
          HasMaxDeg L.length ((L.map fun r : Fin (2 * n) =>
            if r.1 % 2 = 0 then psiBar (σ ⟨r.1 / 2, by omega⟩) else psi (σ ⟨r.1 / 2, by omega⟩)).prod) := by
        intro L; induction L with
        | nil => simp; exact hasMaxDeg_one
        | cons r t ih =>
          rw [List.length_cons, List.map_cons, List.prod_cons, add_comm]
          refine HasMaxDeg.mul ?_ ih
          split_ifs <;> exact hasMaxDeg_gen _
      simpa only [Finset.length_sort] using hL (S.sort (· ≤ ·))
    rw [berezinInt_apply]
    refine hdeg Finset.univ ?_
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩)
  conv_lhs => rw [eq_sum_monomial a]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single Finset.univ (fun S _ hS => by rw [map_smul, map_smul, hmono S hS, smul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [map_smul, htop, map_smul, berezinInt_monomial_univ, smul_eq_mul, mul_one]; rfl

/-- Sign-free Berezin Fubini across any bijection `e : Fin n ≃ Fin n₁ ⊕ Fin n₂`. -/
theorem berezinInt_split_equiv {n n₁ n₂ : ℕ} (hdim : n₁ + n₂ = n) (e : Fin n ≃ Fin n₁ ⊕ Fin n₂)
    (a : Grassmann (2 * n₁)) (b : Grassmann (2 * n₂)) :
    let castEq : 2 * n₁ + 2 * n₂ = 2 * n := by omega
    let φ : Grassmann (2 * n₁ + 2 * n₂) →ₐ[ℂ] Grassmann (2 * n) :=
      evalOdd (fun r => gen (Fin.cast castEq r)) (fun _ => gen_mul_self _) (fun _ _ => gen_mul_comm _ _)
    let σ : Equiv.Perm (Fin n) := e.trans (finSumFinEquiv.trans (finCongr hdim))
    berezinInt (pairPerm σ.symm (φ (embedL a * embedR b))) = berezinInt a * berezinInt b := by
  intro castEq φ σ
  rw [berezinInt_pairPerm]
  have hφ : ∀ x : Grassmann (2 * n₁ + 2 * n₂), berezinInt (φ x) = berezinInt x := fun x => by
    have hmono : ∀ S : Finset (Fin (2 * n₁ + 2 * n₂)),
        φ (monomial S) = monomial (S.map (finCongr castEq).toEmbedding) := fun S => by
      dsimp only [φ]; rw [evalOdd_monomial]
      have hSlt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
      have hlt : ((S.sort (· ≤ ·)).map (Fin.cast castEq)).Pairwise (· < ·) := List.pairwise_map.mpr (hSlt.imp id)
      rw [show (S.sort (· ≤ ·)).map (fun i => gen (Fin.cast castEq i)) =
          ((S.sort (· ≤ ·)).map (Fin.cast castEq)).map gen from by rw [List.map_map]; rfl,
        list_prod_gen_of_pairwise_lt _ hlt]
      congr 1; ext y; simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_map]; rfl
    conv_lhs => rw [eq_sum_monomial x]
    conv_rhs => rw [eq_sum_monomial x]
    simp_rw [map_sum, map_smul, hmono, berezinInt_apply, monomial_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hiff : Finset.univ = S.map (finCongr castEq).toEmbedding ↔ Finset.univ = S := by
      constructor <;> intro h <;> ext y
      · have hy : finCongr castEq y ∈ S.map (finCongr castEq).toEmbedding := h ▸ Finset.mem_univ _; simpa using hy
      · simp [← h]
    rw [if_congr hiff rfl rfl]
  rw [hφ, berezinInt_embedL_mul_embedR]

end GrassmannConjAndFubini

/-! ### 3. `SU(N)` Haar Matrix-Entry Orthogonality (`N ≥ 2` and `N ≥ 3`) -/

section SUNHaarOrthogonality

private lemma diagPhase_suN {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ∃ D : CompactSU N, ∀ (U : CompactSU N) (a b : Fin N),
      (D * U).1 a b = (if a = i then Complex.I else if a = j then -Complex.I else 1) * U.1 a b ∧
      (U * D).1 a b = U.1 a b * (if b = i then Complex.I else if b = j then -Complex.I else 1) := by
  let v : Fin N → ℂ := fun k => if k = i then Complex.I else if k = j then -Complex.I else 1
  have hD : Matrix.diagonal v ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext a b; simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, v]; by_cases hai : a = i; simp [hai]; by_cases haj : a = j; (subst haj; simp [hij.symm]); simp [hai, haj]
      · simp [hab, Ne.symm hab]
    · rw [Matrix.det_diagonal]
      have hj_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i),
        ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin N)).erase i) v hj_mem,
        Finset.prod_eq_one fun k hk => by simp [v, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]]
      simp [v, hij.symm]
  refine ⟨⟨Matrix.diagonal v, hD⟩, fun U a b => ⟨Matrix.diagonal_mul v U.1 a b, ?_⟩⟩
  change (U.1 * Matrix.diagonal v) a b = U.1 a b * v b
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- **Exact `SU(N)` Weingarten / Schur Orthogonality (`N ≥ 2`):**
`∫_{SU(N)} U_{a b} (U⁻¹)_{c d} dU = (1 / N) δ_{a d} δ_{b c}`. -/
theorem suNHaar_entry_mul_inv_entry {N : ℕ} (_hN : 2 ≤ N) (a b c d : Fin N) :
    ∫ U : CompactSU N, U.1 a b * (U⁻¹).1 c d ∂(suNHaarMeasure N) =
      if a = d ∧ b = c then (1 : ℂ) / (N : ℂ) else 0 := by
  by_cases had : a = d
  · subst had
    by_cases hbc : b = c
    · subst hbc; simp only [and_self, ↓reduceIte]
      have h1 : ∀ U : CompactSU N, U.1 a b * (U⁻¹).1 b a = Complex.ofRealCLM (‖U.1 a b‖ ^ 2) := fun U => by
        change U.1 a b * star (U.1 a b) = (((‖U.1 a b‖ ^ 2 : ℝ) : ℂ))
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [h1]
      have hint : Integrable (fun U : CompactSU N => ‖U.1 a b‖ ^ 2) (suNHaarMeasure N) :=
        integrable_of_continuous_compact ((continuous_norm.comp (continuous_suN_entry N a b)).pow 2)
      rw [Complex.ofRealCLM.integral_comp_comm hint, suNHaar_norm_entry_sq N a b]
      change (((1 / (N : ℝ) : ℝ) : ℂ)) = 1 / (N : ℂ); push_cast; rfl
    · simp only [hbc, and_false, ↓reduceIte]
      have hcb : c ≠ b := Ne.symm hbc
      obtain ⟨D, hD⟩ := diagPhase_suN hbc
      have hshift : ∫ U : CompactSU N, U.1 a b * (U⁻¹).1 c a ∂(suNHaarMeasure N) =
          -(∫ U : CompactSU N, U.1 a b * (U⁻¹).1 c a ∂(suNHaarMeasure N)) := by
        conv_lhs => rw [← integral_mul_right_eq_self (μ := suNHaarMeasure N) (fun U : CompactSU N => U.1 a b * (U⁻¹).1 c a) D]
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        dsimp only
        have h1 := (hD U a b).2; have h2 := (hD U a c).2
        have hinv : ((U * D)⁻¹).1 c a = star ((U * D).1 a c) := rfl
        have hinv0 : (U⁻¹).1 c a = star (U.1 a c) := rfl
        rw [hinv, hinv0, h1, h2]
        simp only [↓reduceIte, hcb, star_mul', Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (U.1 a b * (starRingEnd ℂ) (U.1 a c)) * hI2
      exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination hshift)).resolve_left two_ne_zero
  · simp only [had, false_and, ↓reduceIte]
    have hda : d ≠ a := Ne.symm had
    obtain ⟨D, hD⟩ := diagPhase_suN had
    have hshift : ∫ U : CompactSU N, U.1 a b * (U⁻¹).1 c d ∂(suNHaarMeasure N) =
        -(∫ U : CompactSU N, U.1 a b * (U⁻¹).1 c d ∂(suNHaarMeasure N)) := by
      conv_lhs => rw [← integral_mul_left_eq_self (μ := suNHaarMeasure N) (fun U : CompactSU N => U.1 a b * (U⁻¹).1 c d) D]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      have h1 := (hD U a b).1; have h2 := (hD U d c).1
      have hinv : ((D * U)⁻¹).1 c d = star ((D * U).1 d c) := rfl
      have hinv0 : (U⁻¹).1 c d = star (U.1 d c) := rfl
      rw [hinv, hinv0, h1, h2]
      simp only [↓reduceIte, hda, star_mul', Complex.star_def, map_neg, Complex.conj_I, neg_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (U.1 a b * (starRingEnd ℂ) (U.1 d c)) * hI2
    exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination hshift)).resolve_left two_ne_zero

/-- **Vanishing of `∫_{SU(N)} U_{a b} U_{c d} dU = 0` for all `N ≥ 3`** via `ℤ_N`-center phase. -/
theorem suNHaar_entry_mul_entry_eq_zero {N : ℕ} (hN : 3 ≤ N) (a b c d : Fin N) :
    ∫ U : CompactSU N, U.1 a b * U.1 c d ∂(suNHaarMeasure N) = 0 := by
  have hN2 : 2 ≤ N := by omega
  have hζ2_ne : (suNCenterPhase N) ^ 2 ≠ 1 := by
    rw [suNCenterPhase, ← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]; rintro ⟨k, hk⟩
    have hdiv : (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hdiv] at hk
    have hre : 2 * (2 * Real.pi / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.im hk
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hk_eq : (2 : ℝ) / (N : ℝ) = (k : ℝ) := by field_simp [hNne] at hre; exact (div_eq_iff hNne).mpr (by linarith)
    have hkpos : (0 : ℤ) < k := Int.cast_pos.mp (by rw [← hk_eq]; positivity)
    have hklt : k < 1 := Int.cast_lt.mp (by rw [← hk_eq]; push_cast; rw [div_lt_one (by exact_mod_cast (by omega : 0 < N))]; exact_mod_cast (by omega : 2 < N))
    omega
  have hshift : ∫ U : CompactSU N, U.1 a b * U.1 c d ∂(suNHaarMeasure N) =
      (suNCenterPhase N) ^ 2 * ∫ U : CompactSU N, U.1 a b * U.1 c d ∂(suNHaarMeasure N) := by
    conv_lhs => rw [← integral_mul_left_eq_self (μ := suNHaarMeasure N) (fun U : CompactSU N => U.1 a b * U.1 c d) (suNCenterGen N hN2)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    have hmul : ∀ i j : Fin N, (suNCenterGen N hN2 * U).1 i j = suNCenterPhase N * U.1 i j := fun i j => by
      change ((suNCenterGen N hN2).1 * U.1) i j = _
      rw [suNCenterGen_val, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hmul a b, hmul c d]; ring
  exact (mul_eq_zero.mp (show (1 - (suNCenterPhase N) ^ 2) * _ = 0 by linear_combination hshift)).resolve_left (sub_ne_zero.mpr hζ2_ne.symm)

end SUNHaarOrthogonality

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
