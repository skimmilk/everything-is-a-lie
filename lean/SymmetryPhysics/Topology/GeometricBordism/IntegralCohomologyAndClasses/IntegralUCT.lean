/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Int.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Torsion.Basic
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralHomologyMV

/-!
# Integral Universal Coefficient Theorem for Singular Homology and Cohomology

Establishes free submodules of `ι →₀ ℤ` and the integral Universal Coefficient Theorem
consequences used in Poincaré duality and unimodularity of the intersection pairing:
1. `submodule_free_of_finsupp_int`: every `ℤ`-submodule of `ι →₀ ℤ` is free over `ℤ`.
2. `intRelKronecker_surjective` and `intHomologyKronecker_surjective`: the Kronecker pairing
   `H^n(S, A; ℤ) →ₗ[ℤ] Hom_ℤ(H_n(S, A; ℤ), ℤ)` is unconditionally surjective.
3. `intRelKronecker_bijective_of_prev_free`: when `n = 0` or `Module.Free ℤ (IntRelHomology S A (n - 1))`,
   `intRelKronecker S A n` is a `ℤ`-linear equivalence.
4. `intHomologyKronecker_ker_eq_torsion`: when `n = 0` or `Module.Finite ℤ (IntHomology S (n - 1))`,
   `LinearMap.ker (intHomologyKronecker S n) = Submodule.torsion ℤ (IntCohomology S n)`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

lemma intKronecker_simplex (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) (σ : S _⦋n⦌) :
    intKronecker S n α (intSimplexChain S σ) = α σ := by
  change intKronecker S n α (Finsupp.single σ 1) = α σ
  rw [intKronecker_single, mul_one]

private abbrev intRelSubcomplexCycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℤ (intRelCycles S A n) :=
  LinearMap.range ((intChainMap A.ι n).codRestrict (intRelCycles S A n) (intChainMap_ι_mem_relCycles S A n))

/-- Every submodule of `ι →₀ ℤ` is free over `ℤ`, via a basis constructed by transfinite
induction on a well-ordering of `ι`. -/
theorem submodule_free_of_finsupp_int {ι : Type*} (N : Submodule ℤ (ι →₀ ℤ)) : Module.Free ℤ N := by
  classical
  let lt : ι → ι → Prop := WellOrderingRel
  have hwf : WellFounded lt := IsWellFounded.wf
  let Nle (i : ι) : Submodule ℤ N :=
    { carrier := { x | ∀ j ∈ x.1.support, j = i ∨ lt j i }
      zero_mem' := fun _ h => by simp at h
      add_mem' := fun hx hy j hj => (Finset.mem_union.mp (Finsupp.support_add hj)).elim (hx j) (hy j)
      smul_mem' := fun r _ hx j hj => hx j (Finsupp.support_smul hj) }
  let I (i : ι) : Ideal ℤ := Submodule.map ((Finsupp.lapply i).comp N.subtype) (Nle i)
  let d (i : ι) : ℤ := Submodule.IsPrincipal.generator (I i)
  have hd_span : ∀ i, I i = Ideal.span {d i} := fun i => (Submodule.IsPrincipal.span_singleton_generator (I i)).symm
  have hd_mem : ∀ i, d i ∈ I i := fun i => by rw [hd_span i]; exact Ideal.subset_span (Set.mem_singleton _)
  let κ := { i : ι // d i ≠ 0 }
  let b : κ → N := fun k => Classical.choose (hd_mem k.1)
  have hb_le : ∀ k : κ, b k ∈ Nle k.1 := fun k => (Classical.choose_spec (hd_mem k.1)).1
  have hb_val : ∀ k : κ, (b k).1 k.1 = d k.1 := fun k => (Classical.choose_spec (hd_mem k.1)).2
  have hmax_finset : ∀ (s : Finset ι), s.Nonempty → ∃ m ∈ s, ∀ j ∈ s, j = m ∨ lt j m := by
    intro s hs
    refine Finset.induction_on s (fun h => (Finset.not_nonempty_empty h).elim) (fun a t ha ih _ => ?_) hs
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih ht
      rcases trichotomous_of lt a m with hlt | heq | hgt
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun j hj => (Finset.mem_insert.mp hj).elim (fun hja => hja ▸ Or.inr hlt) (hmax j)⟩
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun j hj => (Finset.mem_insert.mp hj).elim (fun hja => Or.inl (hja.trans heq)) (hmax j)⟩
      · exact ⟨a, Finset.mem_insert_self a t, fun j hj => (Finset.mem_insert.mp hj).elim Or.inl fun hjt =>
          (hmax j hjt).elim (fun hjm => hjm ▸ Or.inr hgt) (fun hjm => Or.inr (Trans.trans hjm hgt))⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨a, Finset.mem_singleton_self a, fun j hj => Or.inl (Finset.mem_singleton.mp hj)⟩
  have hli : LinearIndependent ℤ b := by
    rw [linearIndependent_iff']
    intro s g hsum
    by_contra hne; push Not at hne
    let s' := s.filter fun k => g k ≠ 0
    have hs' : s'.Nonempty := by obtain ⟨k, hk, hgk⟩ := hne; exact ⟨k, Finset.mem_filter.mpr ⟨hk, hgk⟩⟩
    obtain ⟨m, hm, hmax⟩ := hmax_finset (s'.image Subtype.val) (hs'.image _)
    obtain ⟨km, hkm, rfl⟩ := Finset.mem_image.mp hm
    have h0 : (∑ k ∈ s, g k • b k).1 km.1 = 0 := by rw [hsum]; rfl
    rw [Submodule.coe_sum, Finsupp.finsetSum_apply] at h0
    have hterm : ∀ k ∈ s, (g k • b k).1 km.1 = if k = km then g km * d km.1 else 0 := fun k hk => by
      by_cases hkk : k = km
      · subst hkk; simp only [↓reduceIte, Submodule.coe_smul_of_tower, Finsupp.smul_apply, smul_eq_mul, hb_val]
      · simp only [hkk, ↓reduceIte, Submodule.coe_smul_of_tower, Finsupp.smul_apply, smul_eq_mul]
        by_cases hgk : g k = 0
        · simp [hgk]
        · have hk' : k.1 ∈ s'.image Subtype.val := Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hgk⟩, rfl⟩
          have hlt : lt k.1 km.1 := (hmax k.1 hk').resolve_left fun heq => hkk (Subtype.ext heq)
          have hzero : (b k).1 km.1 = 0 := by
            by_contra hnz
            rcases hb_le k km.1 (Finsupp.mem_support_iff.mpr hnz) with heq | hgt
            · exact hkk (Subtype.ext heq.symm)
            · exact irrefl_of lt km.1 (Trans.trans hgt hlt)
          simp [hzero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s km, if_pos (Finset.mem_filter.mp hkm).1] at h0
    exact (mul_ne_zero (Finset.mem_filter.mp hkm).2 km.2) h0
  have hsp : Submodule.span ℤ (Set.range b) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have haux : ∀ i : ι, ∀ y : N, (∀ j ∈ y.1.support, j = i ∨ lt j i) → y ∈ Submodule.span ℤ (Set.range b) := fun i =>
      hwf.induction (C := fun i => ∀ y : N, (∀ j ∈ y.1.support, j = i ∨ lt j i) → y ∈ Submodule.span ℤ (Set.range b)) i
        fun i ih y hy => by
          by_cases hyi : y.1 i = 0
          · by_cases hy0 : y.1.support.Nonempty
            · obtain ⟨m, hm, hmax⟩ := hmax_finset y.1.support hy0
              have hlt : lt m i := (hy m hm).resolve_left fun h => (Finsupp.mem_support_iff.mp hm) (h ▸ hyi)
              exact ih m hlt y hmax
            · have : y = 0 := Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hy0))
              rw [this]; exact Submodule.zero_mem _
          · have hmem : y.1 i ∈ I i := ⟨y, hy, rfl⟩
            rw [hd_span i, Ideal.mem_span_singleton] at hmem
            rcases hmem with ⟨q, hq⟩
            have hdi : d i ≠ 0 := fun h0 => hyi (by rw [hq, h0, zero_mul])
            let y' : N := y - q • b ⟨i, hdi⟩
            have hy'_supp : ∀ j ∈ y'.1.support, lt j i := fun j hj => by
              have hj' : j ∈ y.1.support ∨ j ∈ (b ⟨i, hdi⟩).1.support := by
                rcases Finset.mem_union.mp (Finsupp.support_sub hj) with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Finsupp.support_smul h2)
              have hle : j = i ∨ lt j i := hj'.elim (hy j) (hb_le ⟨i, hdi⟩ j)
              refine hle.resolve_left fun hji => (Finsupp.mem_support_iff.mp hj) ?_
              rw [hji]; change y.1 i - q * (b ⟨i, hdi⟩).1 i = 0; rw [hb_val, hq]; ring
            have hy'_mem : y' ∈ Submodule.span ℤ (Set.range b) := by
              by_cases hne : y'.1.support.Nonempty
              · obtain ⟨m, hm, hmax⟩ := hmax_finset y'.1.support hne
                exact ih m (hy'_supp m hm) y' hmax
              · have : y' = 0 := Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne))
                rw [this]; exact Submodule.zero_mem _
            have hEq : y = y' + q • b ⟨i, hdi⟩ := by simp [y']
            rw [hEq]; exact Submodule.add_mem _ hy'_mem (Submodule.smul_mem _ q (Submodule.subset_span ⟨⟨i, hdi⟩, rfl⟩))
    by_cases hne : x.1.support.Nonempty
    · obtain ⟨m, _, hmax⟩ := hmax_finset x.1.support hne
      exact haux m x hmax
    · have : x = 0 := Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne))
      rw [this]; exact Submodule.zero_mem _
  exact Module.Free.of_basis (Module.Basis.mk hli (le_of_eq hsp.symm))

private lemma exists_retract_of_quot_free {M : Type*} [AddCommGroup M] (N : Submodule ℤ M)
    [Module.Free ℤ (M ⧸ N)] : ∃ r : M →ₗ[ℤ] N, ∀ x : N, r x.1 = x := by
  let b := Module.Free.chooseBasis ℤ (M ⧸ N)
  let s : (M ⧸ N) →ₗ[ℤ] M := (Finsupp.linearCombination ℤ fun i => Classical.choose (Submodule.Quotient.mk_surjective N (b i))).comp b.repr.toLinearMap
  have hs : ∀ q, N.mkQ (s q) = q := fun q => by
    conv_rhs => rw [← b.linearCombination_repr q]
    change N.mkQ (Finsupp.linearCombination ℤ _ (b.repr q)) = Finsupp.linearCombination ℤ b (b.repr q)
    rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [N.mkQ.map_smul, Submodule.mkQ_apply, Classical.choose_spec (Submodule.Quotient.mk_surjective N (b i))]
  refine ⟨{ toFun := fun m => ⟨m - s (N.mkQ m), (Submodule.Quotient.mk_eq_zero N).mp (by change N.mkQ (m - s (N.mkQ m)) = 0; rw [map_sub, hs, sub_self])⟩
            map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
            map_smul' := fun r x => Subtype.ext (by simp only [RingHom.id_apply, SetLike.val_smul, N.mkQ.map_smul, s.map_smul, smul_sub]) },
    fun x => Subtype.ext (by change x.1 - s (N.mkQ x.1) = x.1; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr x.2, map_zero, sub_zero])⟩

private def relChainFinsuppEquiv (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    (IntChain S n ⧸ intSubcomplexChains S A n) ≃ₗ[ℤ] ({ σ : S _⦋n⦌ // σ ∉ A.obj (op ⦋n⦌) } →₀ ℤ) := by
  classical
  let proj : IntChain S n →ₗ[ℤ] ({ σ : S _⦋n⦌ // σ ∉ A.obj (op ⦋n⦌) } →₀ ℤ) :=
    Finsupp.lsum ℤ fun σ => if h : σ ∈ A.obj (op ⦋n⦌) then 0 else Finsupp.lsingle (R := ℤ) ⟨σ, h⟩
  let incl : ({ σ : S _⦋n⦌ // σ ∉ A.obj (op ⦋n⦌) } →₀ ℤ) →ₗ[ℤ] IntChain S n :=
    Finsupp.lsum ℤ fun σ => Finsupp.lsingle (R := ℤ) σ.1
  have hker : intSubcomplexChains S A n ≤ LinearMap.ker proj := by
    rintro _ ⟨a, rfl⟩; rw [LinearMap.mem_ker]
    refine Finsupp.induction_linear a (by simp) (fun _ _ h1 h2 => by rw [map_add, map_add, h1, h2, add_zero]) fun τ r => ?_
    rw [intChainMap_single]; dsimp only [proj]; rw [Finsupp.lsum_single]
    have hτ : ((A.ι.app (op ⦋n⦌) τ) : S _⦋n⦌) ∈ A.obj (op ⦋n⦌) := τ.2
    rw [dif_pos hτ, LinearMap.zero_apply]
  refine LinearEquiv.ofLinearMap (Submodule.liftQ _ proj hker) ((intSubcomplexChains S A n).mkQ.comp incl)
    (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring <| by
      change proj (incl (Finsupp.single σ 1)) = Finsupp.single σ 1
      dsimp only [incl, proj]; rw [Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.lsum_single, dif_neg σ.2, Finsupp.lsingle_apply])
    (Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun σ => LinearMap.ext_ring <| by
      change (intSubcomplexChains S A n).mkQ (incl (proj (Finsupp.single σ 1))) = (intSubcomplexChains S A n).mkQ (Finsupp.single σ 1)
      dsimp only [proj, incl]; rw [Finsupp.lsum_single]
      by_cases h : σ ∈ A.obj (op ⦋n⦌)
      · rw [dif_pos h, LinearMap.zero_apply, map_zero, map_zero]; symm
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨Finsupp.single (⟨σ, h⟩ : (A : SSet.{0}) _⦋n⦌) 1, intChainMap_single A.ι n _ 1⟩
      · rw [dif_neg h, Finsupp.lsingle_apply, Finsupp.lsum_single, Finsupp.lsingle_apply])

private lemma exists_cycles_retract (S : SSet.{0}) (n : ℕ) :
    ∃ r : IntChain S n →ₗ[ℤ] intCycles S n, ∀ z : intCycles S n, r z.1 = z := by
  have : Module.Free ℤ (IntChain S n ⧸ intCycles S n) := by
    cases n with
    | zero =>
      have : Subsingleton (IntChain S 0 ⧸ intCycles S 0) := ⟨fun a b => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr trivial⟩
      exact Module.Free.of_subsingleton ℤ _
    | succ k =>
      have hker : LinearMap.ker (intBoundary S k) = intCycles S (k + 1) := rfl
      let eB : (IntChain S (k + 1) ⧸ intCycles S (k + 1)) ≃ₗ[ℤ] LinearMap.range (intBoundary S k) :=
        LinearMap.quotKerEquivRange (intBoundary S k)
      have := submodule_free_of_finsupp_int (LinearMap.range (intBoundary S k))
      exact Module.Free.of_equiv eB.symm
  exact exists_retract_of_quot_free (intCycles S n)

private lemma exists_relCycles_retract (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    ∃ r : IntChain S n →ₗ[ℤ] (intRelCycles S A n ⧸ intRelSubcomplexCycles S A n),
      (∀ z : intRelCycles S A n, r z.1 = (intRelSubcomplexCycles S A n).mkQ z) ∧
      (∀ w ∈ intSubcomplexChains S A n, r w = 0) := by
  let Q := IntChain S n ⧸ intSubcomplexChains S A n
  let ZQ : Submodule ℤ Q := Submodule.map (intSubcomplexChains S A n).mkQ (intRelCycles S A n)
  have : Module.Free ℤ (Q ⧸ ZQ) := by
    cases n with
    | zero =>
      have : Subsingleton (Q ⧸ ZQ) := ⟨fun a b => by
        obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨q', rfl⟩ := Submodule.Quotient.mk_surjective _ b
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c - c', trivial, rfl⟩⟩
      exact Module.Free.of_subsingleton ℤ _
    | succ k =>
      let dQ : Q →ₗ[ℤ] (IntChain S k ⧸ intSubcomplexChains S A k) :=
        Submodule.mapQ _ _ (intBoundary S k) (by
          rintro _ ⟨a, rfl⟩
          change intBoundary S k (intChainMap A.ι (k + 1) a) ∈ intSubcomplexChains S A k
          rw [← intChainMap_boundary]; exact ⟨intBoundary _ k a, rfl⟩)
      have hker : LinearMap.ker dQ = ZQ := by
        ext q; obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q; constructor
        · intro hc; exact ⟨c, (Submodule.Quotient.mk_eq_zero (intSubcomplexChains S A k)).mp (LinearMap.mem_ker.mp hc), rfl⟩
        · rintro ⟨c', hc', hcc⟩
          have hsub : (intSubcomplexChains S A (k + 1)).mkQ (c - c') = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hcc.symm
          rcases (Submodule.Quotient.mk_eq_zero _).mp hsub with ⟨a, ha⟩
          have hc_eq : c = c' + intChainMap A.ι (k + 1) a := by rw [ha]; abel
          have hbd_mem : intBoundary S k c ∈ intSubcomplexChains S A k := by
            rw [hc_eq, map_add, ← intChainMap_boundary]; exact Submodule.add_mem _ hc' ⟨intBoundary _ k a, rfl⟩
          exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (intSubcomplexChains S A k)).mpr hbd_mem)
      let eB : (Q ⧸ ZQ) ≃ₗ[ℤ] LinearMap.range dQ := (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivRange dQ)
      let N : Submodule ℤ ({ σ : S _⦋k⦌ // σ ∉ A.obj (op ⦋k⦌) } →₀ ℤ) := Submodule.map (relChainFinsuppEquiv S A k).toLinearMap (LinearMap.range dQ)
      have := submodule_free_of_finsupp_int N
      let eN : LinearMap.range dQ ≃ₗ[ℤ] N := LinearEquiv.ofBijective
        (((relChainFinsuppEquiv S A k).toLinearMap.comp (LinearMap.range dQ).subtype).codRestrict N fun x => ⟨x.1, x.2, rfl⟩)
        ⟨fun x y h => Subtype.ext ((relChainFinsuppEquiv S A k).injective (congrArg Subtype.val h)),
         fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
      exact Module.Free.of_equiv (eB.trans eN).symm
  obtain ⟨rQ, hrQ⟩ := exists_retract_of_quot_free ZQ
  let eZ : (intRelCycles S A n ⧸ intRelSubcomplexCycles S A n) ≃ₗ[ℤ] ZQ :=
    LinearEquiv.ofBijective
      (Submodule.liftQ _ (((intSubcomplexChains S A n).mkQ.comp (intRelCycles S A n).subtype).codRestrict ZQ fun z => ⟨z.1, z.2, rfl⟩)
        (by rintro _ ⟨a, rfl⟩; exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩)))
      ⟨(LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun q hq => by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hq) with ⟨a, ha⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, Subtype.ext ha⟩),
       fun ⟨_, c, hc, rfl⟩ => ⟨(intRelSubcomplexCycles S A n).mkQ ⟨c, hc⟩, rfl⟩⟩
  refine ⟨eZ.symm.toLinearMap.comp (rQ.comp (intSubcomplexChains S A n).mkQ), fun z => ?_, fun w hw => ?_⟩
  · change eZ.symm (rQ ((intSubcomplexChains S A n).mkQ z.1)) = _
    have h1 : (intSubcomplexChains S A n).mkQ z.1 = (eZ ((intRelSubcomplexCycles S A n).mkQ z)).1 := rfl
    rw [h1, hrQ]; exact eZ.symm_apply_apply _
  · change eZ.symm (rQ (Submodule.Quotient.mk w)) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hw, map_zero, map_zero]

/-- **Universal Coefficient Surjectivity (Relative):** `intRelKronecker S A n` is unconditionally
surjective onto `Hom_ℤ(H_n(S, A; ℤ), ℤ)`. -/
theorem intRelKronecker_surjective (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Function.Surjective (intRelKronecker S A n) := by
  intro φ
  obtain ⟨r, hr_id, hr_sub⟩ := exists_relCycles_retract S A n
  let φQ : (intRelCycles S A n ⧸ intRelSubcomplexCycles S A n) →ₗ[ℤ] ℤ :=
    Submodule.liftQ _ (φ.comp (intRelHomologyMk S A n)) (by
      rintro _ ⟨a, rfl⟩
      exact (congrArg φ ((Submodule.Quotient.mk_eq_zero (intRelBoundaries S A n)).mpr (Submodule.mem_sup_right ⟨a, rfl⟩))).trans (map_zero φ))
  let α : IntCochain S n := fun σ => φQ (r (intSimplexChain S σ))
  have hα_eval : ∀ z : IntChain S n, intKronecker S n α z = φQ (r z) := fun z =>
    Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ c => by
      rw [intKronecker_single, show Finsupp.single σ c = c • intSimplexChain S σ by rw [intSimplexChain, Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, map_zsmul, smul_eq_mul, mul_comm]
  have hα_rel : α ∈ intRelCochains S A n := by
    rw [intRelCochains_mem_iff]; intro σ hσ
    have hmem : intSimplexChain S σ ∈ intSubcomplexChains S A n :=
      ⟨Finsupp.single (⟨σ, hσ⟩ : (A : SSet.{0}) _⦋n⦌) 1, intChainMap_single A.ι n _ 1⟩
    change φQ (r (intSimplexChain S σ)) = 0; rw [hr_sub _ hmem, map_zero]
  have hα_cyc : intCoboundary S n α = 0 := funext fun τ => by
    rw [← intKronecker_simplex S (n + 1) (intCoboundary S n α) τ, intKronecker_coboundary, hα_eval]
    have hmem : intBoundary S n (intSimplexChain S τ) ∈ intRelCycles S A n := intBoundary_mem_relCycles S A n _
    rw [hr_id ⟨_, hmem⟩]
    exact (congrArg φ ((Submodule.Quotient.mk_eq_zero (intRelBoundaries S A n)).mpr (Submodule.mem_sup_left ⟨intSimplexChain S τ, rfl⟩))).trans (map_zero φ)
  refine ⟨intRelCohomologyMk S A n ⟨α, hα_rel, hα_cyc⟩, LinearMap.ext fun x => Quotient.inductionOn' x fun z => ?_⟩
  change intKronecker S n α z.1 = φ (intRelHomologyMk S A n z)
  rw [hα_eval, hr_id z]; rfl

/-- **Universal Coefficient Surjectivity (Absolute):** `intHomologyKronecker S n` is unconditionally
surjective onto `Hom_ℤ(H_n(S; ℤ), ℤ)`. -/
theorem intHomologyKronecker_surjective (S : SSet.{0}) (n : ℕ) :
    Function.Surjective (intHomologyKronecker S n) := by
  intro φ
  obtain ⟨r, hr_id⟩ := exists_cycles_retract S n
  let α : IntCochain S n := fun σ => φ (intHomologyMk S n (r (intSimplexChain S σ)))
  have hα_eval : ∀ z : IntChain S n, intKronecker S n α z = φ (intHomologyMk S n (r z)) := fun z =>
    Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ c => by
      rw [intKronecker_single, show Finsupp.single σ c = c • intSimplexChain S σ by rw [intSimplexChain, Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, map_zsmul, map_zsmul, smul_eq_mul, mul_comm]
  have hα_cyc : intCoboundary S n α = 0 := funext fun τ => by
    rw [← intKronecker_simplex S (n + 1) (intCoboundary S n α) τ, intKronecker_coboundary, hα_eval]
    rw [hr_id ⟨intBoundary S n (intSimplexChain S τ), intBoundary_mem_cycles S n _⟩]
    exact (congrArg φ ((Submodule.Quotient.mk_eq_zero (intBoundaries S n)).mpr ⟨intSimplexChain S τ, rfl⟩)).trans (map_zero φ)
  refine ⟨intCohomologyMk S n ⟨α, hα_cyc⟩, LinearMap.ext fun x => Quotient.inductionOn' x fun z => ?_⟩
  change intKronecker S n α z.1 = φ (intHomologyMk S n z)
  rw [hα_eval, hr_id z]

/-- **Universal Coefficient Bijectivity (Relative):** if `n = 0` or `Module.Free ℤ (IntRelHomology S A (n - 1))`,
then `intRelKronecker S A n` is a `ℤ`-linear equivalence. -/
theorem intRelKronecker_bijective_of_prev_free (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    (hprev : n = 0 ∨ Module.Free ℤ (IntRelHomology S A (n - 1))) :
    Function.Bijective (intRelKronecker S A n) := by
  refine ⟨(LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx => ?_), intRelKronecker_surjective S A n⟩
  refine Quotient.inductionOn' x (fun α hα => ?_) hx
  have hvan : ∀ z : intRelCycles S A n, intKronecker S n α.1 z.1 = 0 := fun z => LinearMap.congr_fun hα (intRelHomologyMk S A n z)
  cases n with
  | zero =>
    refine (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => ?_))
    have := hvan ⟨intSimplexChain S σ, trivial⟩; rwa [intKronecker_simplex] at this
  | succ k =>
    have : Module.Free ℤ (IntRelHomology S A k) := hprev.resolve_left (Nat.succ_ne_zero k)
    let B : Submodule ℤ (intRelCycles S A k ⧸ intRelSubcomplexCycles S A k) :=
      Submodule.map (intRelSubcomplexCycles S A k).mkQ (intRelBoundaries S A k)
    have : Module.Free ℤ ((intRelCycles S A k ⧸ intRelSubcomplexCycles S A k) ⧸ B) := by
      let e : ((intRelCycles S A k ⧸ intRelSubcomplexCycles S A k) ⧸ B) ≃ₗ[ℤ] IntRelHomology S A k :=
        LinearEquiv.ofBijective
          (Submodule.liftQ _ (Submodule.liftQ _ (intRelHomologyMk S A k)
              (by rintro _ ⟨a, rfl⟩; exact (Submodule.Quotient.mk_eq_zero (intRelBoundaries S A k)).mpr (Submodule.mem_sup_right ⟨a, rfl⟩)))
            (by rintro _ ⟨w, hw, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr hw))
          ⟨(LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun q hq => by
              obtain ⟨q', rfl⟩ := Submodule.Quotient.mk_surjective _ q
              obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
              exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, (Submodule.Quotient.mk_eq_zero _).mp hq, rfl⟩),
           fun y => by obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; exact ⟨B.mkQ ((intRelSubcomplexCycles S A k).mkQ z), rfl⟩⟩
      exact Module.Free.of_equiv e.symm
    obtain ⟨rB, hrB⟩ := exists_retract_of_quot_free B
    obtain ⟨rZ, hrZ_id, hrZ_sub⟩ := exists_relCycles_retract S A k
    have hliftB : ∀ b : B, ∃ w : IntChain S (k + 1),
        (intRelSubcomplexCycles S A k).mkQ ⟨intBoundary S k w, intBoundary_mem_relCycles S A k w⟩ = b.1 := fun b => by
      rcases b.2 with ⟨z, hz, hzb⟩
      rcases Submodule.mem_sup.mp hz with ⟨_, ⟨w, rfl⟩, _, ⟨a, rfl⟩, hsum⟩
      have h1 : intBoundary S k w + intChainMap A.ι k a = z.1 := congrArg Subtype.val hsum
      refine ⟨w, ?_⟩; rw [← hzb]; symm; rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, Subtype.ext (by change intChainMap A.ι k a = z.1 - intBoundary S k w; rw [← h1]; abel)⟩
    have huniqB : ∀ (w w' : IntChain S (k + 1)),
        (intRelSubcomplexCycles S A k).mkQ ⟨intBoundary S k w, intBoundary_mem_relCycles S A k w⟩ =
        (intRelSubcomplexCycles S A k).mkQ ⟨intBoundary S k w', intBoundary_mem_relCycles S A k w'⟩ →
        intKronecker S (k + 1) α.1 w = intKronecker S (k + 1) α.1 w' := fun w w' hww => by
      rw [← sub_eq_zero, ← map_sub]
      have h0 : (intRelSubcomplexCycles S A k).mkQ (⟨intBoundary S k w, intBoundary_mem_relCycles S A k w⟩ - ⟨intBoundary S k w', intBoundary_mem_relCycles S A k w'⟩) = 0 := by
        rw [map_sub, hww, sub_self]
      rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨a, ha⟩
      exact hvan ⟨w - w', ⟨a, by rw [map_sub]; exact congrArg Subtype.val ha⟩⟩
    let φB : B →ₗ[ℤ] ℤ :=
      { toFun := fun b => intKronecker S (k + 1) α.1 (hliftB b).choose
        map_add' := fun b₁ b₂ => by
          set w₁ := (hliftB b₁).choose; set w₂ := (hliftB b₂).choose
          have hw1 := (hliftB b₁).choose_spec; have hw2 := (hliftB b₂).choose_spec
          refine (huniqB (hliftB (b₁ + b₂)).choose (w₁ + w₂) ?_).trans (map_add _ _ _)
          rw [(hliftB (b₁ + b₂)).choose_spec]; change b₁.1 + b₂.1 = _
          rw [← hw1, ← hw2, ← map_add]; congr 1; exact Subtype.ext (map_add _ _ _).symm
        map_smul' := fun r b => by
          set w := (hliftB b).choose; have hw := (hliftB b).choose_spec
          refine (huniqB (hliftB (r • b)).choose (r • w) ?_).trans (map_zsmul _ _ _)
          rw [(hliftB (r • b)).choose_spec]; change r • b.1 = _
          rw [← hw, ← map_zsmul]; congr 1; exact Subtype.ext (map_zsmul _ _ _).symm }
    let β : IntCochain S k := fun τ => φB (rB (rZ (intSimplexChain S τ)))
    have hβ_eval : ∀ c : IntChain S k, intKronecker S k β c = φB (rB (rZ c)) := fun c =>
      Finsupp.induction_linear c (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun τ r => by
        rw [intKronecker_single, show Finsupp.single τ r = r • intSimplexChain S τ by rw [intSimplexChain, Finsupp.smul_single, smul_eq_mul, mul_one],
          map_zsmul, map_zsmul, map_zsmul, smul_eq_mul, mul_comm]
    have hβ_rel : β ∈ intRelCochains S A k := (intRelCochains_mem_iff _ _ _).mpr fun τ hτ => by
      have hmem : intSimplexChain S τ ∈ intSubcomplexChains S A k :=
        ⟨Finsupp.single (⟨τ, hτ⟩ : (A : SSet.{0}) _⦋k⦌) 1, intChainMap_single A.ι k _ 1⟩
      change φB (rB (rZ (intSimplexChain S τ))) = 0; rw [hrZ_sub _ hmem, map_zero, map_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨β, hβ_rel⟩, Subtype.ext (funext fun σ => ?_)⟩
    change intCoboundary S k β σ = α.1 σ
    rw [← intKronecker_simplex S (k + 1) (intCoboundary S k β) σ, intKronecker_coboundary, hβ_eval]
    have hbd_mem : intBoundary S k (intSimplexChain S σ) ∈ intRelCycles S A k := intBoundary_mem_relCycles S A k _
    rw [hrZ_id ⟨_, hbd_mem⟩]
    let bσ : B := ⟨(intRelSubcomplexCycles S A k).mkQ ⟨_, hbd_mem⟩, ⟨_, Submodule.mem_sup_left ⟨intSimplexChain S σ, rfl⟩, rfl⟩⟩
    rw [← intKronecker_simplex S (k + 1) α.1 σ]
    change φB (rB bσ.1) = intKronecker S (k + 1) α.1 (intSimplexChain S σ)
    rw [hrB bσ]; exact huniqB (hliftB bσ).choose (intSimplexChain S σ) (hliftB bσ).choose_spec

/-- **Kernel of `intHomologyKronecker` is Torsion:** whenever `n = 0` or
`Module.Finite ℤ (IntHomology S (n - 1))`, `ker(intHomologyKronecker S n) = Submodule.torsion ℤ (IntCohomology S n)`. -/
theorem intHomologyKronecker_ker_eq_torsion (S : SSet.{0}) (n : ℕ)
    (hfin : n = 0 ∨ Module.Finite ℤ (IntHomology S (n - 1))) :
    LinearMap.ker (intHomologyKronecker S n) = Submodule.torsion ℤ (IntCohomology S n) := by
  classical
  apply le_antisymm
  · intro x hx
    cases n with
    | zero =>
      have h0 : x = 0 := by
        refine Quotient.inductionOn' x (fun α hα => (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => ?_))) hx
        have h1 : intKronecker S 0 α.1 (intSimplexChain S σ) = 0 := LinearMap.congr_fun hα (intHomologyMk S 0 ⟨intSimplexChain S σ, trivial⟩)
        rwa [intKronecker_simplex] at h1
      rw [h0]; exact Submodule.zero_mem _
    | succ k =>
      have : Module.Finite ℤ (IntHomology S k) := hfin.resolve_left (Nat.succ_ne_zero k)
      let T : Submodule ℤ (IntHomology S k) := Submodule.torsion ℤ (IntHomology S k)
      rcases IsNoetherian.noetherian T with ⟨s, hs⟩
      have hkill_elem : ∀ t ∈ s, ∃ m : ℤ, m ≠ 0 ∧ m • t = 0 := fun t ht => by
        rcases (hs ▸ Submodule.subset_span ht : t ∈ T) with ⟨⟨m, hm⟩, hmt⟩
        exact ⟨m, mem_nonZeroDivisors_iff_ne_zero.mp hm, hmt⟩
      let N : ℤ := ∏ t ∈ s, if ht : t ∈ s then (hkill_elem t ht).choose else 1
      have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht => by rw [dif_pos ht]; exact (hkill_elem t ht).choose_spec.1
      have hN_kill : ∀ t ∈ T, N • t = 0 := fun t ht => by
        rw [← hs] at ht
        refine Submodule.span_induction (fun y hy => ?_) (zsmul_zero N) (fun _ _ _ _ h1 h2 => by rw [zsmul_add, h1, h2, add_zero])
          (fun r _ _ h1 => by rw [smul_comm, h1, smul_zero]) ht
        have hy' : y ∈ s := Finset.mem_coe.mp hy
        have hdvd : (hkill_elem y hy').choose ∣ N := by
          have := Finset.dvd_prod_of_mem (fun t => if ht : t ∈ s then (hkill_elem t ht).choose else 1) hy'
          rwa [dif_pos hy'] at this
        rcases hdvd with ⟨q, hq⟩; rw [hq, mul_comm, mul_smul, (hkill_elem y hy').choose_spec.2, zsmul_zero]
      have : Module.Finite ℤ (IntHomology S k ⧸ T) := Module.Finite.of_surjective T.mkQ (Submodule.Quotient.mk_surjective T)
      have : Module.IsTorsionFree ℤ (IntHomology S k ⧸ T) := by
        rw [Module.isTorsionFree_iff_smul_eq_zero]
        rintro a q hq; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective T q
        by_cases ha : a = 0
        · exact Or.inl ha
        · right; refine (Submodule.Quotient.mk_eq_zero T).mpr ?_
          have hq' : T.mkQ (a • y) = 0 := by rw [map_zsmul]; exact hq
          rcases (Submodule.Quotient.mk_eq_zero T).mp hq' with ⟨⟨m, hm⟩, hmy⟩
          refine ⟨⟨m * a, mul_mem hm (mem_nonZeroDivisors_iff_ne_zero.mpr ha)⟩, ?_⟩
          change (m * a) • y = 0; rw [mul_smul]; exact hmy
      have : Module.Free ℤ (IntHomology S k ⧸ T) := Module.free_of_finite_type_torsion_free'
      let Z' : Submodule ℤ (intCycles S k) := Submodule.comap (intHomologyMk S k) T
      have : Module.Free ℤ (intCycles S k ⧸ Z') := by
        let e : (intCycles S k ⧸ Z') ≃ₗ[ℤ] (IntHomology S k ⧸ T) :=
          LinearEquiv.ofBijective
            (Submodule.liftQ _ (T.mkQ.comp (intHomologyMk S k)) (fun z hz => (Submodule.Quotient.mk_eq_zero T).mpr hz))
            ⟨(LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun q hq => by
                obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
                exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero T).mp hq)),
             fun q => by obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective T q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; exact ⟨Z'.mkQ z, rfl⟩⟩
        exact Module.Free.of_equiv e.symm
      obtain ⟨pZ', hpZ'⟩ := exists_retract_of_quot_free Z'
      obtain ⟨rC, hrC_id⟩ := exists_cycles_retract S k
      refine ⟨⟨N, mem_nonZeroDivisors_iff_ne_zero.mpr hN_ne⟩, ?_⟩
      refine Quotient.inductionOn' x (fun α hα => ?_) hx
      have hvan : ∀ z : intCycles S (k + 1), intKronecker S (k + 1) α.1 z.1 = 0 := fun z => LinearMap.congr_fun hα (intHomologyMk S (k + 1) z)
      have hliftN : ∀ z : Z', ∃ w : IntChain S (k + 1), intBoundary S k w = N • z.1.1 := fun z => by
        have h0 : intHomologyMk S k (N • z.1) = 0 := by rw [map_zsmul]; exact hN_kill _ z.2
        rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨w, hw⟩; exact ⟨w, congrArg Subtype.val hw⟩
      have huniqN : ∀ (w w' : IntChain S (k + 1)), intBoundary S k w = intBoundary S k w' →
          intKronecker S (k + 1) α.1 w = intKronecker S (k + 1) α.1 w' := fun w w' hww => by
        rw [← sub_eq_zero, ← map_sub]; exact hvan ⟨w - w', by change intBoundary S k _ = 0; rw [map_sub, hww, sub_self]⟩
      let φN : Z' →ₗ[ℤ] ℤ :=
        { toFun := fun z => intKronecker S (k + 1) α.1 (hliftN z).choose
          map_add' := fun z₁ z₂ => (huniqN _ ((hliftN z₁).choose + (hliftN z₂).choose) (by
            rw [(hliftN (z₁ + z₂)).choose_spec, map_add, (hliftN z₁).choose_spec, (hliftN z₂).choose_spec]
            exact smul_add N z₁.1.1 z₂.1.1)).trans (map_add _ _ _)
          map_smul' := fun r z => (huniqN _ (r • (hliftN z).choose) (by
            rw [(hliftN (r • z)).choose_spec, map_zsmul, (hliftN z).choose_spec]; exact smul_comm N r z.1.1)).trans (map_zsmul _ _ _) }
      let β : IntCochain S k := fun τ => φN (pZ' (rC (intSimplexChain S τ)))
      have hβ_eval : ∀ c : IntChain S k, intKronecker S k β c = φN (pZ' (rC c)) := fun c =>
        Finsupp.induction_linear c (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun τ r => by
          rw [intKronecker_single, show Finsupp.single τ r = r • intSimplexChain S τ by rw [intSimplexChain, Finsupp.smul_single, smul_eq_mul, mul_one],
            map_zsmul, map_zsmul, map_zsmul, smul_eq_mul, mul_comm]
      change N • intCohomologyMk S (k + 1) α = 0; rw [← map_zsmul]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext (funext fun σ => ?_)⟩
      change intCoboundary S k β σ = (N • α).1 σ
      rw [← intKronecker_simplex S (k + 1) (intCoboundary S k β) σ, intKronecker_coboundary, hβ_eval]
      let zb : Z' := ⟨⟨intBoundary S k (intSimplexChain S σ), intBoundary_mem_cycles S k _⟩, by
        have h0 : intHomologyMk S k ⟨intBoundary S k (intSimplexChain S σ), intBoundary_mem_cycles S k _⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero (intBoundaries S k)).mpr ⟨intSimplexChain S σ, rfl⟩
        change intHomologyMk S k _ ∈ T; rw [h0]; exact Submodule.zero_mem T⟩
      rw [hrC_id zb.1, hpZ' zb]
      exact (huniqN (hliftN zb).choose (N • intSimplexChain S σ) ((hliftN zb).choose_spec.trans (map_zsmul _ _ _).symm)).trans
        (by rw [map_zsmul, intKronecker_simplex]; rfl)
  · rintro x ⟨⟨m, hm⟩, hmx⟩
    change m • x = 0 at hmx
    rw [LinearMap.mem_ker]; ext z
    have h0 : m * (intHomologyKronecker S n x z) = 0 := by
      have := LinearMap.congr_fun (congrArg (intHomologyKronecker S n) hmx) z
      simpa only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] using this
    exact (mul_eq_zero.mp h0).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hm)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
