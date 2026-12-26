/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalSerreExact
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialPostnikov
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingleGroupKanEquiv

/-!
# Rational Acyclicity of Torsion `K(T, n)` and the Rational Whitehead Theorem

Establishes the rational Hurewicz/Whitehead pipeline for Kan complexes without any finite
generation hypotheses on homotopy groups:

1. **Divisibility criterion (`subsingleton_hom_rat_iff_torsion`):** for any abelian group `A`,
   `Subsingleton (A →+ ℚ)` holds if and only if every element of `A` is torsion.
2. **Rational acyclicity of torsion Eilenberg–MacLane spaces (`em_one_rat_cohomology_vanish_of_torsion`,
   `em_rat_cohomology_vanish_of_torsion`):** for any torsion abelian group `T`, every integral
   `q`-cycle in `K(T, 1)` (`q > 0`) lies in a finitely generated (hence finite) subgroup `H ≤ T`,
   where the `em1Cone` averaging chain homotopy kills `|H| • [z]`. Propagated to all `K(T, n)`
   (`n ≥ 1`) via `ratCohomology_iso_of_fiber_acyclic`.
3. **Postnikov detection and Rational Whitehead (`postnikovStage_ratAcyclic_of_torsion`,
   `torsion_kanPi_of_rat_vanish`, `rational_whitehead_space`):** if `f : X ⟶ Y` between
   `(k - 1)`-connected (`k ≥ 3`) Kan complexes induces bijections on `H^d(-; ℚ)` for
   `1 ≤ d ≤ N + 1` (`N + 1 < 2 * k - 1`), then `ker(f_*)` and `coker(f_*)` are torsion in all
   degrees `m + 2 ≤ N`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop KanLoop KanLoopPi
open SingleGroupKan SimplicialPostnikov KanSpectrumHofib IntegralCohomology
open RationalTopology RationalSerreExact Mod2Whitehead

namespace SymmetryPhysics.Topology.GeometricBordism.RationalWhitehead

/-! ### 1. Torsion Criterion via `Hom_ℤ(A, ℚ)` and Finite Closure -/

/-- For any abelian group `A`, `Subsingleton (A →+ ℚ)` holds iff every element of `A` is torsion. -/
theorem subsingleton_hom_rat_iff_torsion (A : Type*) [AddCommGroup A] :
    Subsingleton (A →+ ℚ) ↔ ∀ x : A, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x = 0 := by
  constructor
  · intro hsub x; by_contra hnt; push Not at hnt
    have hfree : ∀ k : ℤ, k • x = 0 → k = 0 := fun k hk => by
      by_contra hk0
      have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      have hna : (k.natAbs : ℤ) • x = 0 := by
        rcases Int.natAbs_eq k with h | h
        · rw [← h]; exact hk
        · rw [show (k.natAbs : ℤ) = -k by omega, neg_zsmul, hk, neg_zero]
      exact hnt k.natAbs hpos hna
    let K : Submodule ℤ A := Submodule.span ℤ {x}
    have hmem : ∀ y : K, ∃ k : ℤ, k • x = y.1 := fun y => Submodule.mem_span_singleton.mp y.2
    let φ : K →ₗ[ℤ] ℚ :=
      { toFun := fun y => ((hmem y).choose : ℚ)
        map_add' := fun y₁ y₂ => by
          have heq : (hmem (y₁ + y₂)).choose = (hmem y₁).choose + (hmem y₂).choose :=
            sub_eq_zero.mp (hfree _ (by
              rw [sub_zsmul, add_zsmul, (hmem (y₁ + y₂)).choose_spec, (hmem y₁).choose_spec, (hmem y₂).choose_spec]
              simp only [Submodule.coe_add]; exact add_neg_cancel _))
          rw [heq, Int.cast_add]
        map_smul' := fun c y => by
          have heq : (hmem (c • y)).choose = c * (hmem y).choose :=
            sub_eq_zero.mp (hfree _ (by
              rw [sub_zsmul, mul_zsmul, (hmem (c • y)).choose_spec, (hmem y).choose_spec]
              simp only [Submodule.coe_smul_of_tower]; exact add_neg_cancel _))
          simp only [RingHom.id_apply, zsmul_eq_mul]; rw [heq, Int.cast_mul] }
    obtain ⟨ψ, hψ⟩ := exists_extend_intLinearMap_rat K φ
    have hxK : x ∈ K := Submodule.subset_span (Set.mem_singleton x)
    have hψx : ψ x = 1 := by
      have h1 := hψ ⟨x, hxK⟩
      have hc : (hmem ⟨x, hxK⟩).choose = 1 :=
        sub_eq_zero.mp (hfree _ (by rw [sub_zsmul, one_zsmul, (hmem ⟨x, hxK⟩).choose_spec]; exact add_neg_cancel x))
      change ψ x = ((hmem ⟨x, hxK⟩).choose : ℚ) at h1; rw [hc, Int.cast_one] at h1; exact h1
    have h0 := congrArg (fun f : A →+ ℚ => f x) (hsub.elim ψ.toAddMonoidHom 0)
    change ψ x = 0 at h0; rw [hψx] at h0; exact one_ne_zero h0
  · intro htor; refine ⟨fun f g => AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨n, hn, hnx⟩ := htor x
    have hf : (n : ℚ) * f x = 0 := by
      have h1 := congrArg f hnx; rw [map_zsmul, map_zero, zsmul_eq_mul, Int.cast_natCast] at h1; exact h1
    have hg : (n : ℚ) * g x = 0 := by
      have h1 := congrArg g hnx; rw [map_zsmul, map_zero, zsmul_eq_mul, Int.cast_natCast] at h1; exact h1
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact ((mul_eq_zero.mp hf).resolve_left hn0).trans ((mul_eq_zero.mp hg).resolve_left hn0).symm

/-- Every finitely generated subgroup of a torsion abelian group is finite. -/
private lemma addSubgroup_closure_finite_of_torsion {T : Type*} [AddCommGroup T]
    (htor : ∀ t : T, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • t = 0) (S : Finset T) :
    Finite (AddSubgroup.closure (S : Set T)) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ x : AddSubgroup.closure ((∅ : Finset T) : Set T), x.1 = 0 := fun x =>
      AddSubgroup.mem_bot.mp (by simpa using x.2)
    exact @Finite.of_subsingleton _ ⟨fun a b => Subtype.ext ((h0 a).trans (h0 b).symm)⟩
  | insert a s _ ih =>
    obtain ⟨n, hn, hna⟩ := htor a
    have hmod : ∀ m : ℤ, ((m % (n : ℤ)).toNat : ℤ) • a = m • a := fun m => by
      have hge : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
      rw [Int.toNat_of_nonneg hge]
      have hdiv : (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) = m := Int.mul_ediv_add_emod m (n : ℤ)
      calc (m % (n : ℤ)) • a = (m / (n : ℤ)) • ((n : ℤ) • a) + (m % (n : ℤ)) • a := by rw [hna, zsmul_zero, zero_add]
        _ = ((n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ)) • a := by rw [add_zsmul, mul_comm, mul_zsmul]
        _ = m • a := by rw [hdiv]
    let f : Fin n × AddSubgroup.closure (s : Set T) → AddSubgroup.closure ((insert a s : Finset T) : Set T) :=
      fun p => ⟨(p.1.1 : ℤ) • a + p.2.1, AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
        (AddSubgroup.closure_mono (by intro x hx; simp [hx]) p.2.2)⟩
    have hsurj : Function.Surjective f := by
      let H : AddSubgroup T :=
        { carrier := {t | ∃ (k : Fin n) (h : AddSubgroup.closure (s : Set T)), (k.1 : ℤ) • a + h.1 = t}
          zero_mem' := ⟨⟨0, hn⟩, 0, by simp⟩
          add_mem' := by
            rintro _ _ ⟨k₁, h₁, rfl⟩ ⟨k₂, h₂, rfl⟩
            refine ⟨⟨(k₁.1 + k₂.1) % n, Nat.mod_lt _ hn⟩, h₁ + h₂, ?_⟩
            have h1 : (((k₁.1 + k₂.1) % n : ℕ) : ℤ) • a = ((k₁.1 + k₂.1 : ℕ) : ℤ) • a := by
              have hq := hmod (k₁.1 + k₂.1 : ℕ)
              rwa [show ((k₁.1 + k₂.1 : ℕ) : ℤ) % (n : ℤ) = (((k₁.1 + k₂.1) % n : ℕ) : ℤ) from (Int.natCast_emod _ _).symm,
                Int.toNat_natCast] at hq
            rw [h1, Nat.cast_add, add_zsmul]; change _ + (h₁.1 + h₂.1) = _; abel
          neg_mem' := by
            rintro _ ⟨k, h, rfl⟩
            have hlt : (-(k.1 : ℤ)) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
            have hge : 0 ≤ (-(k.1 : ℤ)) % (n : ℤ) := Int.emod_nonneg _ (by omega)
            refine ⟨⟨((-(k.1 : ℤ)) % (n : ℤ)).toNat, by omega⟩, -h, ?_⟩
            rw [hmod (-(k.1 : ℤ)), neg_zsmul, AddSubgroup.coe_neg]; abel }
      have hle : AddSubgroup.closure ((insert a s : Finset T) : Set T) ≤ H :=
        (AddSubgroup.closure_le H).mpr fun t ht => by
          rcases Finset.mem_insert.mp ht with rfl | hts
          · have hlt : (1 : ℤ) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
            have hge : 0 ≤ (1 : ℤ) % (n : ℤ) := Int.emod_nonneg _ (by omega)
            refine ⟨⟨((1 : ℤ) % (n : ℤ)).toNat, by omega⟩, 0, ?_⟩
            rw [hmod 1, one_zsmul]; simp
          · exact ⟨⟨0, hn⟩, ⟨t, AddSubgroup.subset_closure hts⟩, by simp⟩
      intro y; rcases hle y.2 with ⟨k, h, hkh⟩; exact ⟨(k, h), Subtype.ext hkh⟩
    exact Finite.of_surjective f hsurj

/-! ### 2. Rational Acyclicity of `K(T, n)` for Any Torsion Abelian Group `T` -/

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
    have hd0 : (Δ[r + 1] : SSet.{0}).δ 0 τ = pairSimp (r + 1) (τ 1) (τ 2) h12 := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    have hd1 : (Δ[r + 1] : SSet.{0}).δ 1 τ = pairSimp (r + 1) (τ 0) (τ 2) h02 := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    have hd2 : (Δ[r + 1] : SSet.{0}).δ 2 τ = pairSimp (r + 1) (τ 0) (τ 1) h01 := SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
    simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]; rw [Fin.sum_univ_three, hd0, hd1, hd2]
    change (1 : ℤ) • em1ConeVal g α (τ 1) (τ 2) + (-1 : ℤ) • em1ConeVal g α (τ 0) (τ 2) + ((-1 : ℤ) ^ 2) • em1ConeVal g α (τ 0) (τ 1) = 0
    have hgoal : ∀ (a b c : Fin (r + 2)), a ≤ b → b ≤ c →
        (1 : ℤ) • em1ConeVal g α b c + (-1 : ℤ) • em1ConeVal g α a c + ((-1 : ℤ) ^ 2) • em1ConeVal g α a b = 0 := by
      intro a b c hab hbc
      refine Fin.cases (fun hab => ?_) (fun i hab => ?_) a hab
      · refine Fin.cases (fun hbc => ?_) (fun j hbc => ?_) b hbc
        · refine Fin.cases (by simp [em1ConeVal]) (fun k => by simp [em1ConeVal]; abel) c
        · refine Fin.cases (fun h => absurd h (by simp)) (fun k hjk => ?_) c hbc
          have hjk' : j ≤ k := Fin.succ_le_succ_iff.mp hjk
          have hcoc := em1_cocycle_triple α 0 j k (Fin.zero_le j) hjk'
          simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ, dif_pos hjk', one_zsmul, neg_one_zsmul, show (-1 : ℤ) ^ 2 = 1 by decide]
          rw [← hcoc]; abel
      · refine Fin.cases (fun h _ => absurd h (by simp)) (fun j hij hbc => ?_) b hab hbc
        refine Fin.cases (fun h => absurd h (by simp)) (fun k hjk => ?_) c hbc
        have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij; have hjk' : j ≤ k := Fin.succ_le_succ_iff.mp hjk
        have hcoc := em1_cocycle_triple α i j k hij' hjk'
        simp only [em1ConeVal, Fin.cases_succ, dif_pos hij', dif_pos hjk', dif_pos (le_trans hij' hjk'),
          one_zsmul, neg_one_zsmul, show (-1 : ℤ) ^ 2 = 1 by decide]
        rw [← hcoc]; abel
    exact hgoal (τ 0) (τ 1) (τ 2) h01 h12⟩

private lemma em1Cone_δ0 {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r⦌) :
    (simplicialEM G 1).δ 0 (em1Cone g α) = α := by
  apply Subtype.ext; funext φ; have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  change em1ConeVal g α ((0 : Fin (r + 2)).succAbove (φ 0)) ((0 : Fin (r + 2)).succAbove (φ 1)) = α.1 φ
  simp only [em1ConeVal, Fin.succAbove_zero, Fin.cases_succ, dif_pos hle]
  exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))

private lemma em1Cone_δ1 {G : Type} [AddCommGroup G] {r : ℕ} (g : G) (α : (simplicialEM G 1) _⦋r + 1⦌) :
    (simplicialEM G 1).δ 1 (em1Cone g α) = em1Cone (g + α.1 (pairSimp (r + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) := by
  apply Subtype.ext; funext φ; have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  have hsa0 : (1 : Fin (r + 3)).succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp)
  have hsas : ∀ j : Fin (r + 1), (1 : Fin (r + 3)).succAbove j.succ = j.succ.succ := fun j => Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])
  have hd : ∀ (a b : Fin (r + 1)) (hab : a ≤ b), ((simplicialEM G 1).δ 0 α).1 (pairSimp r a b hab) =
      α.1 (pairSimp (r + 1) a.succ b.succ (Fin.succ_le_succ_iff.mpr hab)) :=
    fun _ _ _ => congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
  change em1ConeVal g α ((1 : Fin (r + 3)).succAbove (φ 0)) ((1 : Fin (r + 3)).succAbove (φ 1)) =
    em1ConeVal (g + α.1 (pairSimp (r + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) (φ 0) (φ 1)
  have hgoal : ∀ (a b : Fin (r + 2)), a ≤ b → em1ConeVal g α ((1 : Fin (r + 3)).succAbove a) ((1 : Fin (r + 3)).succAbove b) =
      em1ConeVal (g + α.1 (pairSimp (r + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) a b := by
    intro a b hab
    refine Fin.cases (fun _ => ?_) (fun i hab => ?_) a hab
    · refine Fin.cases ?_ (fun j => ?_) b
      · rw [hsa0]; rfl
      · rw [hsa0, hsas j]; simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ, hd 0 j (Fin.zero_le j)]
        have hcoc := em1_cocycle_triple α 0 (Fin.succ 0) j.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
        have hsum : α.1 (pairSimp (r + 1) 0 j.succ (Fin.zero_le _)) = α.1 (pairSimp (r + 1) 0 (Fin.succ 0) (Fin.zero_le _)) +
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
  apply Subtype.ext; funext φ; have hle : φ 0 ≤ φ 1 := stdSimplex.monotone_apply φ (by decide)
  have hsa0 : s.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
  have hsas : ∀ j : Fin (r + 1), s.succ.succAbove j.succ = (s.succAbove j).succ := fun j => Fin.succ_succAbove_succ s j
  have hs0 : s.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_of_ne_zero hs)
  change em1ConeVal g α (s.succ.succAbove (φ 0)) (s.succ.succAbove (φ 1)) = em1ConeVal g ((simplicialEM G 1).δ s α) (φ 0) (φ 1)
  have hgoal : ∀ (a b : Fin (r + 2)), a ≤ b → em1ConeVal g α (s.succ.succAbove a) (s.succ.succAbove b) =
      em1ConeVal g ((simplicialEM G 1).δ s α) a b := by
    intro a b hab
    refine Fin.cases (fun _ => ?_) (fun i hab => ?_) a hab
    · refine Fin.cases ?_ (fun j => ?_) b
      · rw [hsa0]; rfl
      · rw [hsa0, hsas j]; simp only [em1ConeVal, Fin.cases_zero, Fin.cases_succ]; congr 1
        exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x; exact congrArg Fin.val hs0.symm; rfl))
    · refine Fin.cases (fun h => absurd h (by simp)) (fun j hij => ?_) b hab
      have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij
      rw [hsas i, hsas j]; simp only [em1ConeVal, Fin.cases_succ, dif_pos hij', dif_pos (s.succAbove_le_succAbove_iff.mpr hij')]
      exact congrArg α.1 (SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl))
  exact hgoal (φ 0) (φ 1) hle

private lemma em_one_intHomology_card_kill (H : Type) [AddCommGroup H] [Fintype H] (m : ℕ)
    (u : IntHomology (simplicialEM H 1) (m + 1)) : (Fintype.card H : ℤ) • u = 0 := by
  let K : ∀ r, IntChain (simplicialEM H 1) r →ₗ[ℤ] IntChain (simplicialEM H 1) (r + 1) := fun r =>
    Finsupp.lsum ℤ fun α => ∑ g : H, Finsupp.lsingle (R := ℤ) (em1Cone g α)
  have hK_single : ∀ r α (c : ℤ), K r (Finsupp.single α c) = ∑ g : H, Finsupp.single (em1Cone g α) c := fun r α c => by
    simp [K]
  have hhom : ∀ z : IntChain (simplicialEM H 1) (m + 1),
      intBoundary (simplicialEM H 1) (m + 1) (K (m + 1) z) + K m (intBoundary (simplicialEM H 1) m z) = (Fintype.card H : ℤ) • z := fun z =>
    Finsupp.induction_linear z (by simp) (fun a b ha hb => by simp only [map_add, smul_add]; rw [← ha, ← hb]; abel) fun α c => by
      rw [hK_single, map_sum, intBoundary_single, map_sum]
      have h1 : (∑ g : H, intBoundary (simplicialEM H 1) (m + 1) (Finsupp.single (em1Cone g α) c)) =
          (Fintype.card H : ℤ) • Finsupp.single α c +
          ∑ s : Fin (m + 2), ∑ g : H, Finsupp.single ((simplicialEM H 1).δ s.succ (em1Cone g α)) ((-1 : ℤ) ^ s.succ.val * c) := by
        simp_rw [intBoundary_single]
        have hsplit : ∀ g : H, (∑ i : Fin (m + 3), Finsupp.single ((simplicialEM H 1).δ i (em1Cone g α)) ((-1 : ℤ) ^ i.val * c)) =
            Finsupp.single α c + ∑ s : Fin (m + 2), Finsupp.single ((simplicialEM H 1).δ s.succ (em1Cone g α)) ((-1 : ℤ) ^ s.succ.val * c) := fun g => by
          rw [Fin.sum_univ_succ, em1Cone_δ0, Fin.val_zero, pow_zero, one_mul]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, natCast_zsmul, Finset.sum_comm]
      rw [h1, add_assoc]
      suffices hcancel : (∑ s : Fin (m + 2), ∑ g : H, Finsupp.single ((simplicialEM H 1).δ s.succ (em1Cone g α)) ((-1 : ℤ) ^ s.succ.val * c)) +
          (∑ s : Fin (m + 2), K m (Finsupp.single ((simplicialEM H 1).δ s α) ((-1 : ℤ) ^ s.val * c))) = 0 by
        rw [hcancel, add_zero]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun s _ => ?_
      rw [hK_single]
      have hsign : (-1 : ℤ) ^ s.succ.val * c = -((-1 : ℤ) ^ s.val * c) := by rw [Fin.val_succ, pow_succ]; ring
      simp_rw [hsign, Finsupp.single_neg, Finset.sum_neg_distrib, neg_add_eq_zero]
      by_cases hs : s = 0
      · subst hs
        have h1' : ∀ g : H, (simplicialEM H 1).δ (Fin.succ (0 : Fin (m + 2))) (em1Cone g α) =
            em1Cone (g + α.1 (pairSimp (m + 1) 0 1 (Fin.zero_le _))) ((simplicialEM H 1).δ 0 α) := fun g => em1Cone_δ1 g α
        simp_rw [h1']
        exact Equiv.sum_comp (Equiv.addRight (α.1 (pairSimp (m + 1) 0 1 (Fin.zero_le _))))
          (fun g => Finsupp.single (em1Cone g ((simplicialEM H 1).δ 0 α)) _)
      · exact Finset.sum_congr rfl fun g _ => congrArg (fun τ => Finsupp.single τ _) (em1Cone_δ_succ g α s hs)
  refine Quotient.inductionOn' u fun z => ?_
  change (Fintype.card H : ℤ) • intHomologyMk _ (m + 1) z = 0
  rw [← map_zsmul]; change Submodule.Quotient.mk ((Fintype.card H : ℤ) • z) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨K (m + 1) z.1, Subtype.ext ?_⟩
  have h := hhom z.1; rw [show intBoundary (simplicialEM H 1) m z.1 = 0 from z.2, map_zero, add_zero] at h; exact h

/-- **Rational acyclicity of `K(T, 1)` for ANY torsion abelian group `T` (no finite generation).** -/
theorem em_one_rat_cohomology_vanish_of_torsion (T : Type) [AddCommGroup T]
    (htor : ∀ t : T, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • t = 0) {q : ℕ} (hq : 0 < q) :
    Subsingleton (RatCohomology (simplicialEM T 1) q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have hHtor : ∀ u : IntHomology (simplicialEM T 1) (m + 1), ∃ n : ℕ, 0 < n ∧ (n : ℤ) • u = 0 := fun u => by
    refine Quotient.inductionOn' u fun z => ?_
    have : Finite ((Δ[m + 1] : SSet.{0}) _⦋1⦌) :=
      Finite.of_injective (fun φ : (Δ[m + 1] : SSet.{0}) _⦋1⦌ => fun a : Fin 2 => φ a)
        (fun φ ψ h => SSet.stdSimplex.objEquiv.injective (by ext a; exact congrArg Fin.val (congrFun h a)))
    let _ : Fintype ((Δ[m + 1] : SSet.{0}) _⦋1⦌) := Fintype.ofFinite _
    let S : Finset T := z.1.support.biUnion fun α => Finset.univ.image fun φ => α.1 φ
    let H : AddSubgroup T := AddSubgroup.closure (S : Set T)
    have : Finite H := addSubgroup_closure_finite_of_torsion htor S
    let _ : Fintype H := Fintype.ofFinite H
    let ι : simplicialEM H 1 ⟶ simplicialEM T 1 :=
      { app := fun _ => TypeCat.ofHom fun α => ⟨fun φ => (α.1 φ : T), funext fun σ => by
          have h := congrArg H.subtype (congrFun α.2 σ)
          simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, map_sum, map_zsmul, map_zero] at h ⊢; exact h⟩
        naturality := fun _ _ _ => rfl }
    let liftSimp : ∀ α : (simplicialEM T 1) _⦋m + 1⦌, α ∈ z.1.support → (simplicialEM H 1) _⦋m + 1⦌ := fun α hα =>
      ⟨fun φ => ⟨α.1 φ, AddSubgroup.subset_closure (Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_image.mpr ⟨φ, Finset.mem_univ _, rfl⟩⟩)⟩,
       funext fun σ => Subtype.ext (by
         have h := congrFun α.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply] at h ⊢
         have hsum := map_sum H.subtype (fun x : Fin 3 => (-1 : ℤ) ^ x.val •
           (⟨α.1 ((Δ[m + 1] : SSet.{0}).δ x σ), AddSubgroup.subset_closure (Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩)⟩ : H)) Finset.univ
         exact hsum.trans (by simpa only [map_zsmul, AddSubgroup.coe_subtype, AddSubgroup.coe_zero] using h))⟩
    let zH : IntChain (simplicialEM H 1) (m + 1) :=
      ∑ α ∈ z.1.support.attach, Finsupp.single (liftSimp α.1 α.2) (z.1 α.1)
    have hpush : intChainMap ι (m + 1) zH = z.1 := by
      simp only [zH, map_sum, intChainMap_single]
      have hι : ∀ α : z.1.support, ι.app (op ⦋m + 1⦌) (liftSimp α.1 α.2) = α.1 := fun _ => Subtype.ext (funext fun _ => rfl)
      simp_rw [hι]; exact (Finset.sum_attach z.1.support (fun α => Finsupp.single α (z.1 α))).trans (Finsupp.sum_single z.1)
    have hι_inj : ∀ r, Function.Injective (ι.app (op ⦋r⦌)) := fun _ _ _ h =>
      Subtype.ext (funext fun φ => Subtype.ext (congrFun (congrArg Subtype.val h) φ))
    have hmap_inj : Function.Injective (intChainMap ι m) := fun a b hab =>
      Finsupp.mapDomain_injective (hι_inj m) hab
    have hzH_cyc : zH ∈ intCycles (simplicialEM H 1) (m + 1) := hmap_inj <| by
      rw [intChainMap_boundary, hpush, show intBoundary (simplicialEM T 1) m z.1 = 0 from z.2, map_zero]
    have hkill := congrArg (intHomologyMap ι (m + 1)) (em_one_intHomology_card_kill H m (intHomologyMk _ (m + 1) ⟨zH, hzH_cyc⟩))
    rw [map_zsmul, map_zero] at hkill
    have hmk : intHomologyMap ι (m + 1) (intHomologyMk _ (m + 1) ⟨zH, hzH_cyc⟩) = intHomologyMk _ (m + 1) z :=
      congrArg (intHomologyMk _ (m + 1)) (Subtype.ext hpush)
    rw [hmk] at hkill
    exact ⟨Fintype.card H, Fintype.card_pos_iff.mpr ⟨0⟩, hkill⟩
  have hhom : Subsingleton (IntHomology (simplicialEM T 1) (m + 1) →+ ℚ) :=
    (subsingleton_hom_rat_iff_torsion _).mpr hHtor
  have hlin : Subsingleton (IntHomology (simplicialEM T 1) (m + 1) →ₗ[ℤ] ℚ) :=
    ⟨fun f g => LinearMap.ext fun x => congrArg (fun h : _ →+ ℚ => h x) (hhom.elim f.toAddMonoidHom g.toAddMonoidHom)⟩
  exact (ratKroneckerEquiv (simplicialEM T 1) (m + 1)).toEquiv.subsingleton_congr.mpr hlin

private def singleGroupKanEquiv_rat_of_addEquiv (G : Type) [AddCommGroup G] {F : SSet.{0}} [KanComplex F]
    (f₀ : F _⦋0⦌) (n : ℕ) (hzero : ∀ m ≠ n + 1, Subsingleton (kanPi F f₀ m))
    (e : Additive (kanPi F f₀ (n + 1)) ≃+ G) (k : ℕ) :
    RatCohomology (simplicialEM G (n + 1)) k ≃+ RatCohomology F k :=
  (ratCohomologyEquivSimp _ k).trans
    ((singleGroupKanEquiv_cohomology_of_addEquiv ℚ G f₀ n hzero e k).trans (ratCohomologyEquivSimp F k).symm)

/-- **Rational acyclicity of `K(T, n)` for ANY torsion abelian group `T` and all `n ≥ 1`, `q > 0`.** -/
theorem em_rat_cohomology_vanish_of_torsion (T : Type) [AddCommGroup T]
    (htor : ∀ t : T, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • t = 0) :
    ∀ n ≥ 1, ∀ q > 0, Subsingleton (RatCohomology (simplicialEM T n) q) := by
  intro n; induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ q hq
    cases n with
    | zero => exact em_one_rat_cohomology_vanish_of_torsion T htor hq
    | succ n' =>
      let B := simplicialEM T (n' + 2); let b₀ := simplicialEMBase T (n' + 2)
      have hB : ∀ j < 2, Subsingleton (kanPi B b₀ j) := fun _ hj => kanPi_simplicialEM_ne T (by omega)
      have hL0 : Subsingleton (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) 0) := kanLoopSpaceR_connected b₀ (hB 1 (by omega))
      have hLne : ∀ k ≠ n' + 1, Subsingleton (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) k) := fun k hk => by
        cases k with
        | zero => exact hL0
        | succ k' => exact (kanLoopRPiMulEquiv B b₀ k').toEquiv.subsingleton_congr.mpr (kanPi_simplicialEM_ne T (by omega))
      let eT : Additive (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) (n' + 1)) ≃+ T :=
        (MulEquiv.toAdditive (kanLoopRPiMulEquiv B b₀ n')).trans (kanPi_simplicialEM_self_succ T (n' + 1))
      have hLcoh : ∀ r > 0, Subsingleton (RatCohomology (kanLoopSpaceR B b₀) r) := fun r hr =>
        (singleGroupKanEquiv_rat_of_addEquiv T (kanLoopRBase B b₀) n' hLne eT r).toEquiv.subsingleton_congr.mp (ih (by omega) r hr)
      have hbij := ratCohomology_iso_of_fiber_acyclic (kanPathProjR B b₀) b₀ hB (kanLoopRBase B b₀) hL0 hLcoh hq
      have hP0 : Subsingleton (RatCohomology (kanPathSpaceR B b₀) q) :=
        (ratCohomologyEquivSimp _ q).toEquiv.subsingleton_congr.mpr
          (hurewicz_cohomology_vanish ℚ (kanPathRBase B b₀) hq (Nat.lt_succ_self q) (fun j _ => kanPathSpaceR_pi_subsingleton B b₀ j))
      exact ⟨fun a b => hbij.1 (hP0.elim _ _)⟩

/-! ### 3. Postnikov Rational Detection and the Rational Whitehead Theorem -/

/-- If `X` is simply connected and `π_{j+2}(X)` is torsion for all `j + 2 ≤ m`, then `P_m X` is
rationally acyclic (`H^q(P_m X; ℚ) = 0` for all `q > 0`). -/
theorem postnikovStage_ratAcyclic_of_torsion {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (hX : ∀ j < 2, Subsingleton (kanPi X x₀ j)) (m : ℕ)
    (htor : ∀ j, j + 2 ≤ m → ∀ x : Additive (kanPi X x₀ (j + 2)), ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x = 0) :
    ∀ q > 0, Subsingleton (RatCohomology (postnikovStage X m) q) := by
  induction m with
  | zero =>
    intro q hq
    have hpi : ∀ j, Subsingleton (kanPi (postnikovStage X 0) (postnikovBase X 0 x₀) j) := fun j => by
      cases j with
      | zero => exact (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (le_refl 0))).subsingleton_congr.mp (hX 0 (by omega))
      | succ _ => exact postnikovStage_kanPi_subsingleton x₀ (Nat.zero_lt_succ _)
    exact (ratCohomologyEquivSimp _ q).toEquiv.subsingleton_congr.mpr
      (hurewicz_cohomology_vanish ℚ _ hq (Nat.lt_succ_self q) (fun j _ => hpi j))
  | succ m ih =>
    cases m with
    | zero =>
      intro q hq
      have hpi : ∀ j, Subsingleton (kanPi (postnikovStage X 1) (postnikovBase X 1 x₀) j) := fun j => by
        by_cases hj : j ≤ 1
        · exact (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ hj)).subsingleton_congr.mp (hX j (by omega))
        · exact postnikovStage_kanPi_subsingleton x₀ (by omega)
      exact (ratCohomologyEquivSimp _ q).toEquiv.subsingleton_congr.mpr
        (hurewicz_cohomology_vanish ℚ _ hq (Nat.lt_succ_self q) (fun j _ => hpi j))
    | succ m' =>
      intro q hq
      have hB : ∀ j < 2, Subsingleton (kanPi (postnikovStage X (m' + 1)) (postnikovBase X (m' + 1) x₀) j) :=
        fun j hj => (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (by omega))).subsingleton_congr.mp (hX j hj)
      have hF0 : Subsingleton (kanPi (postnikovFiber X (m' + 1) x₀) (postnikovFiberBase X (m' + 1) x₀) 0) :=
        postnikovFiber_kanPi_subsingleton x₀ (m' + 1) 0 (by omega)
      have hFcoh : ∀ r > 0, Subsingleton (RatCohomology (postnikovFiber X (m' + 1) x₀ : SSet.{0}) r) := fun r hr =>
        (singleGroupKanEquiv_rat_of_addEquiv (Additive (kanPi X x₀ (m' + 2))) (postnikovFiberBase X (m' + 1) x₀) (m' + 1)
          (fun k hk => postnikovFiber_kanPi_subsingleton x₀ (m' + 1) k hk)
          (MulEquiv.toAdditive (postnikovFiber_kanPiMulEquiv x₀ (m' + 1))) r).toEquiv.subsingleton_congr.mp
          (em_rat_cohomology_vanish_of_torsion (Additive (kanPi X x₀ (m' + 2))) (htor m' le_rfl) (m' + 2) (by omega) r hr)
      have hbij := ratCohomology_iso_of_fiber_acyclic (postnikovStep X (m' + 1)) (postnikovBase X (m' + 1) x₀)
        hB (postnikovFiberBase X (m' + 1) x₀) hF0 hFcoh hq
      have hIH := ih (fun j hj => htor j (Nat.le_succ_of_le hj)) q hq
      exact ⟨fun a b => by obtain ⟨u, rfl⟩ := hbij.2 a; obtain ⟨v, rfl⟩ := hbij.2 b; rw [hIH.elim u v]⟩

/-- **Rational Hurewicz detection (no finite generation needed):** if `X` is simply connected and
`H^q(X; ℚ) = 0` for `1 ≤ q ≤ N`, then `π_{m+2}(X)` is torsion for all `m + 2 ≤ N`. -/
theorem torsion_kanPi_of_rat_vanish {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (hX : ∀ j < 2, Subsingleton (kanPi X x₀ j)) {N : ℕ}
    (hcoh : ∀ q, 1 ≤ q → q ≤ N → Subsingleton (RatCohomology X q)) :
    ∀ m, m + 2 ≤ N → ∀ x : Additive (kanPi X x₀ (m + 2)), ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x = 0 := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmN
    let P := postnikovStage X (m + 1); let p := postnikovProj X (m + 1); let p₀ := postnikovBase X (m + 1) x₀
    let F := kanHofibR p p₀; let f₀ : F _⦋0⦌ := kanHofibRBase p (y₀ := p₀) rfl
    have : KanComplex F := kanHofibR_kanComplex p p₀
    have hPsc : ∀ j < 2, Subsingleton (kanPi P p₀ j) := fun j hj =>
      (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (by omega))).subsingleton_congr.mp (hX j hj)
    have hPacyc : ∀ q > 0, Subsingleton (RatCohomology P q) :=
      postnikovStage_ratAcyclic_of_torsion x₀ hX (m + 1) fun j hj => ih j (by omega) (by omega)
    have hL0 : Subsingleton (kanPi (kanLoopSpaceR P p₀) (kanLoopRBase P p₀) 0) := kanLoopSpaceR_connected p₀ (hPsc 1 (by omega))
    have hLacyc : ∀ q > 0, Subsingleton (RatCohomology (kanLoopSpaceR P p₀) q) :=
      kanLoopSpaceR_ratCohomology_vanish_of_acyclic p₀ hPsc hPacyc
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
          · rw [(postnikovStage_kanPi_subsingleton x₀ (by omega)).elim y 1]; exact (kanHofibRDelta p rfl j').map_one
        exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
    have hFpi_bij : Function.Bijective (kanPiMonoidHom (kanHofibRProj p p₀) (x₀ := f₀) (y₀ := x₀) rfl (m + 1)) := by
      refine ⟨(injective_iff_map_eq_one _).mpr fun a ha => ?_, fun x => ?_⟩
      · obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib p rfl (m + 1) a).mp ha
        rw [(postnikovStage_kanPi_subsingleton x₀ (by omega)).elim y 1]; exact (kanHofibRDelta p rfl (m + 1)).map_one
      · exact (kanHofibR_exact_at_source p rfl (m + 1) x).mp ((postnikovStage_kanPi_subsingleton x₀ (by omega)).elim _ 1)
    let iso := kanLoopRIsoHofibRFiber p (rfl : p.app (op ⦋0⦌) x₀ = p₀)
    let f₀H : (kanFiber (kanHofibRProj p p₀) x₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase P p₀)
    have hFH0 : Subsingleton (kanPi (kanFiber (kanHofibRProj p p₀) x₀) f₀H 0) :=
      kanPi_subsingleton_of_iso iso.symm (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _) hL0
    have hFH : ∀ q > 0, Subsingleton (RatCohomology (kanFiber (kanHofibRProj p p₀) x₀ : SSet.{0}) q) :=
      fun q hq => (ratCohomologyEquivOfIso iso q).toEquiv.subsingleton_congr.mpr (hLacyc q hq)
    have hFcoh_bij := ratCohomology_iso_of_fiber_acyclic (kanHofibRProj p p₀) x₀ hX f₀H hFH0 hFH (k := m + 2) (by omega)
    have hFcoh0 : Subsingleton (RatCohomology F (m + 2)) := ⟨fun a b => by
      obtain ⟨u, rfl⟩ := hFcoh_bij.2 a; obtain ⟨v, rfl⟩ := hFcoh_bij.2 b; rw [(hcoh (m + 2) (by omega) hmN).elim u v]⟩
    have hhomF : Subsingleton (Additive (kanPi F f₀ (m + 2)) →+ ℚ) :=
      ((ratCohomologyEquivSimp F (m + 2)).trans (hurewicz_cohomology_equiv ℚ f₀ (m + 1) hFconn)).toEquiv.subsingleton_congr.mp hFcoh0
    let ePi : Additive (kanPi F f₀ (m + 2)) ≃+ Additive (kanPi X x₀ (m + 2)) := MulEquiv.toAdditive (MulEquiv.ofBijective _ hFpi_bij)
    have hhomX : Subsingleton (Additive (kanPi X x₀ (m + 2)) →+ ℚ) := ⟨fun φ ψ => by
      have h := hhomF.elim (φ.comp ePi.toAddMonoidHom) (ψ.comp ePi.toAddMonoidHom)
      refine AddMonoidHom.ext fun x => ?_
      simpa using congrArg (fun g : Additive (kanPi F f₀ (m + 2)) →+ ℚ => g (ePi.symm x)) h⟩
    exact (subsingleton_hom_rat_iff_torsion _).mp hhomX

/-- **Rational Whitehead Theorem (space level, no finite generation needed):** if `f : X ⟶ Y`
between `(k - 1)`-connected (`k ≥ 3`) Kan complexes induces bijections on `H^d(-; ℚ)` for
`1 ≤ d ≤ N + 1` (with `N + 1 < 2 * k - 1`), then `ker(f_*)` and `coker(f_*)` are torsion in all
degrees `m + 2 ≤ N`. -/
theorem rational_whitehead_space {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    {k N : ℕ} (hk : 3 ≤ k) (hX : ∀ j < k, Subsingleton (kanPi X x₀ j))
    (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j)) (hN : N + 1 < 2 * k - 1)
    (hcoh : ∀ d, 1 ≤ d → d ≤ N + 1 → Function.Bijective (ratCohomologyMap f d)) :
    ∀ m, m + 2 ≤ N →
      (∀ x : Additive (kanPi X x₀ (m + 2)), (kanPiMonoidHom f hfx (m + 1)).toAdditive x = 0 →
        ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x = 0) ∧
      (∀ y : Additive (kanPi Y y₀ (m + 2)), ∃ n : ℕ, 0 < n ∧
        ∃ x : Additive (kanPi X x₀ (m + 2)), (kanPiMonoidHom f hfx (m + 1)).toAdditive x = (n : ℤ) • y) := by
  let F := kanHofibR f y₀; let f₀ := kanHofibRBase f hfx
  have hF0 : Subsingleton (kanPi F f₀ 0) := kanHofibR_connected f hfx (hX 0 (by omega)) (kanLoopSpaceR_connected y₀ (hY 1 (by omega)))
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
  have hFcoh : ∀ d, 1 ≤ d → d ≤ N → Subsingleton (RatCohomology F d) :=
    kanHofibR_ratCohomology_vanish_of_cohomologyMap_bijective f hfx (by omega) hX hY hN
      (fun d _ hdN => (hcoh d (by omega) (by omega)).2) (fun d _ hdN => (hcoh d (by omega) hdN).1)
  have hFtor := torsion_kanPi_of_rat_vanish f₀ hFsc hFcoh
  intro m hmN; constructor
  · intro x hx
    obtain ⟨w, hw⟩ := (kanHofibR_exact_at_source f hfx (m + 1) (Additive.toMul x)).mp hx
    obtain ⟨n, hn, hn0⟩ := hFtor m hmN (Additive.ofMul w)
    refine ⟨n, hn, ?_⟩
    have h1 : (kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := x₀) rfl (m + 1)).toAdditive (Additive.ofMul w) = x :=
      congrArg Additive.ofMul hw
    rw [← h1, ← map_zsmul, hn0, map_zero]
  · intro y
    cases m with
    | zero =>
      obtain ⟨x, hx⟩ := (kanHofibR_exact_at_target f hfx 0 (Additive.toMul y)).mp (hF1.elim _ 1)
      exact ⟨1, one_pos, Additive.ofMul x, by rw [Nat.cast_one, one_zsmul]; exact congrArg Additive.ofMul hx⟩
    | succ m' =>
      obtain ⟨n, hn, hn0⟩ := hFtor m' (by omega) ((kanHofibRDelta f hfx (m' + 1)).toAdditive y)
      have hδ0 : (kanHofibRDelta f hfx (m' + 1)).toAdditive ((n : ℤ) • y) = 0 := by rw [map_zsmul]; exact hn0
      obtain ⟨x, hx⟩ := (kanHofibR_exact_at_target f hfx (m' + 1) (Additive.toMul ((n : ℤ) • y))).mp hδ0
      exact ⟨n, hn, Additive.ofMul x, congrArg Additive.ofMul hx⟩

/-- Non-vacuous sanity check: `em_rat_cohomology_vanish_of_torsion` shows `H^3(K(ZMod 2, 2); ℚ) = 0`. -/
theorem rationalWhitehead_sanity : Subsingleton (RatCohomology (simplicialEM (ZMod 2) 2) 3) :=
  em_rat_cohomology_vanish_of_torsion (ZMod 2) (fun x => ⟨2, by omega, by simp [show (2 : ZMod 2) = 0 from rfl]⟩) 2 (by omega) 3 (by omega)

end SymmetryPhysics.Topology.GeometricBordism.RationalWhitehead
