/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPBockstein
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralOrientedManifolds

/-!
# Mod-`p` Finite-Dimensionality and Odd-Primary Acyclicity of `ℝℙ^d`

1. **Finite-dimensionality (`finiteDimensional_modPCohomology_of_intHomology`):**
   if `H_n(S; ℤ)` and `H_{n-1}(S; ℤ)` are finitely generated, `H^n(S; 𝔽_p)` is
   finite-dimensional over `ZMod p`.
2. **Double-cover transfer and `ℝℙ^d` acyclicity (`realProj_modP_acyclic`,
   `realProj_modP_zero_equiv`):** for every odd prime `p`, every singular simplex in `ℝℙ^d`
   lifts uniquely up to sign to `S^d`, yielding a transfer cochain map with `tr ∘ π^* = 2 • id`
   and hence `H^q(ℝℙ^d; 𝔽_p) = 0` for `q ∉ {0, d}`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ModPTopology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

section ModPFiniteDim

private def modPKroneckerChain (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) : IntChain S n →ₗ[ℤ] ZMod p :=
  Finsupp.lsum ℤ fun σ => LinearMap.toSpanSingleton ℤ (ZMod p) (α σ)

private lemma modPKroneckerChain_single (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) (σ : S _⦋n⦌) (c : ℤ) :
    modPKroneckerChain p S n α (Finsupp.single σ c) = c • α σ := by simp [modPKroneckerChain]

private lemma modPKroneckerChain_simplex (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) (σ : S _⦋n⦌) :
    modPKroneckerChain p S n α (intSimplexChain S σ) = α σ := by rw [intSimplexChain, modPKroneckerChain_single, one_zsmul]

private lemma modPKroneckerChain_add (p : ℕ) (S : SSet.{0}) (n : ℕ) (α β : ModPCochain p S n) (z : IntChain S n) :
    modPKroneckerChain p S n (α + β) z = modPKroneckerChain p S n α z + modPKroneckerChain p S n β z :=
  Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]; abel) fun _ _ => by simp [modPKroneckerChain_single, smul_add]

private lemma modPKroneckerChain_smul (p : ℕ) (S : SSet.{0}) (n : ℕ) (r : ZMod p) (α : ModPCochain p S n) (z : IntChain S n) :
    modPKroneckerChain p S n (r • α) z = r * modPKroneckerChain p S n α z :=
  Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2, mul_add]) fun _ _ => by simp only [modPKroneckerChain_single, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; ring

private lemma modPKroneckerChain_boundary (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) (z : IntChain S (n + 1)) :
    modPKroneckerChain p S (n + 1) (modPCoboundary p S n α) z = modPKroneckerChain p S n α (intBoundary S n z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun τ c => by
    rw [show Finsupp.single τ c = c • intSimplexChain S τ by rw [intSimplexChain, Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, map_zsmul, map_zsmul, modPKroneckerChain_simplex]
    congr 1; change ∑ i : Fin (n + 2), (-1 : ZMod p) ^ i.val * α (S.δ i τ) = _
    have hbd : intBoundary S n (intSimplexChain S τ) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • intSimplexChain S (S.δ i τ) := by
      simp [intBoundary, intSimplexChain]
    rw [hbd, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_zsmul, modPKroneckerChain_simplex, zsmul_eq_mul]; simp

private def modPKronecker (p : ℕ) (S : SSet.{0}) (n : ℕ) :
    ModPCohomology p S n →ₗ[ZMod p] (IntHomology S n →ₗ[ℤ] ZMod p) :=
  Submodule.liftQ _
    { toFun := fun α => Submodule.liftQ _ ((modPKroneckerChain p S n α.1).comp (intCycles S n).subtype)
        (by rintro _ ⟨w, rfl⟩; change modPKroneckerChain p S n α.1 (intBoundary S n w) = 0
            rw [← modPKroneckerChain_boundary, show modPCoboundary p S n α.1 = 0 from α.2]
            exact Finsupp.induction_linear w (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ c => by simp [modPKroneckerChain_single])
      map_add' := fun _ _ => LinearMap.ext fun z => Quotient.inductionOn' z fun c => modPKroneckerChain_add p S n _ _ c.1
      map_smul' := fun r _ => LinearMap.ext fun z => Quotient.inductionOn' z fun c => modPKroneckerChain_smul p S n r _ c.1 }
    (by cases n with
      | zero => simp [modPCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩; rw [LinearMap.mem_ker]; refine LinearMap.ext fun z => Quotient.inductionOn' z fun c => ?_
        change modPKroneckerChain p S (k + 1) (modPCoboundary p S k β) c.1 = 0
        rw [modPKroneckerChain_boundary, show intBoundary S k c.1 = 0 from c.2, map_zero])

private lemma finiteDimensional_homInt_zmodP {p : ℕ} [Fact (Nat.Prime p)] {M : Type*} [AddCommGroup M]
    (hM : Module.Finite ℤ M) : FiniteDimensional (ZMod p) (M →ₗ[ℤ] ZMod p) := by
  obtain ⟨s, hs⟩ := hM
  let ev : (M →ₗ[ℤ] ZMod p) →ₗ[ZMod p] (s → ZMod p) :=
    { toFun := fun φ x => φ x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective ev fun φ₁ φ₂ hφ => LinearMap.ext fun z =>
    Submodule.span_induction (p := fun w _ => φ₁ w = φ₂ w) (fun x hx => congrFun hφ ⟨x, hx⟩) (by simp)
      (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun m _ _ h1 => by simp [h1]) (hs ▸ Submodule.mem_top : z ∈ Submodule.span ℤ (s : Set _))

private lemma exists_cycles_retract_modp (S : SSet.{0}) (n : ℕ) :
    ∃ r : IntChain S n →ₗ[ℤ] intCycles S n, ∀ z : intCycles S n, r z.1 = z := by
  have hfree : Module.Free ℤ (IntChain S n ⧸ intCycles S n) := by
    cases n with
    | zero =>
      have : Subsingleton (IntChain S 0 ⧸ intCycles S 0) := ⟨fun a b => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr trivial⟩
      exact Module.Free.of_subsingleton ℤ _
    | succ k => have := submodule_free_of_finsupp_int (LinearMap.range (intBoundary S k)); exact Module.Free.of_equiv (LinearMap.quotKerEquivRange (intBoundary S k)).symm
  let b := Module.Free.chooseBasis ℤ (IntChain S n ⧸ intCycles S n)
  let s : (IntChain S n ⧸ intCycles S n) →ₗ[ℤ] IntChain S n := (Finsupp.linearCombination ℤ fun i => Classical.choose (Submodule.Quotient.mk_surjective (intCycles S n) (b i))).comp b.repr.toLinearMap
  have hs : ∀ q, (intCycles S n).mkQ (s q) = q := fun q => by
    conv_rhs => rw [← b.linearCombination_repr q]
    change (intCycles S n).mkQ (Finsupp.linearCombination ℤ _ (b.repr q)) = Finsupp.linearCombination ℤ b (b.repr q)
    rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun i _ => by rw [(intCycles S n).mkQ.map_smul, Submodule.mkQ_apply, Classical.choose_spec (Submodule.Quotient.mk_surjective (intCycles S n) (b i))]
  refine ⟨{ toFun := fun m => ⟨m - s ((intCycles S n).mkQ m), (Submodule.Quotient.mk_eq_zero _).mp (by change (intCycles S n).mkQ _ = 0; rw [map_sub, hs, sub_self])⟩
            map_add' := fun _ _ => Subtype.ext (by simp [map_add]; abel)
            map_smul' := fun _ _ => Subtype.ext (by simp only [RingHom.id_apply, SetLike.val_smul, map_smul, smul_sub]) },
    fun z => Subtype.ext (by change z.1 - s ((intCycles S n).mkQ z.1) = z.1; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr z.2, map_zero, sub_zero])⟩

/-- If `H_n(S; ℤ)` and `H_{n-1}(S; ℤ)` are finitely generated, then `H^n(S; 𝔽_p)` is
finite-dimensional over `ZMod p`. -/
theorem finiteDimensional_modPCohomology_of_intHomology (p : ℕ) [Fact (Nat.Prime p)] (S : SSet.{0}) (n : ℕ)
    (h_n : Module.Finite ℤ (IntHomology S n)) (h_prev : n = 0 ∨ Module.Finite ℤ (IntHomology S (n - 1))) :
    FiniteDimensional (ZMod p) (ModPCohomology p S n) := by
  have : FiniteDimensional (ZMod p) (IntHomology S n →ₗ[ℤ] ZMod p) := finiteDimensional_homInt_zmodP h_n
  have : FiniteDimensional (ZMod p) (LinearMap.range (modPKronecker p S n)) := inferInstance
  have : FiniteDimensional (ZMod p) (ModPCohomology p S n ⧸ LinearMap.ker (modPKronecker p S n)) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (modPKronecker p S n)).symm
  suffices FiniteDimensional (ZMod p) (LinearMap.ker (modPKronecker p S n)) from
    Module.Finite.of_submodule_quotient (LinearMap.ker (modPKronecker p S n))
  cases n with
  | zero =>
    have : Subsingleton (LinearMap.ker (modPKronecker p S 0)) := ⟨fun a b => Subtype.ext <| by
      have hz : ∀ x : ModPCohomology p S 0, modPKronecker p S 0 x = 0 → x = 0 := fun x hx =>
        Quotient.inductionOn' x (fun α hα => (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => by
          have h1 := LinearMap.congr_fun hα (intHomologyMk S 0 ⟨intSimplexChain S σ, trivial⟩)
          change modPKroneckerChain p S 0 α.1 (intSimplexChain S σ) = 0 at h1
          rwa [modPKroneckerChain_simplex] at h1))) hx
      rw [hz a.1 a.2, hz b.1 b.2]⟩
    exact ⟨⟨∅, by ext z; simp [Subsingleton.elim z 0]⟩⟩
  | succ k =>
    have hprev : Module.Finite ℤ (IntHomology S k) := h_prev.resolve_left (Nat.succ_ne_zero k)
    obtain ⟨s, hs⟩ := hprev
    let liftZ (x : IntHomology S k) : intCycles S k := Classical.choose (Submodule.Quotient.mk_surjective (intBoundaries S k) x)
    let M : Submodule ℤ (intCycles S k) := Submodule.span ℤ (Set.range fun x : s => liftZ x.1)
    have hMB : M ⊔ intBoundaries S k = ⊤ := eq_top_iff.mpr fun z _ => by
      have hmem : intHomologyMk S k z ∈ Submodule.span ℤ (s : Set _) := hs ▸ Submodule.mem_top
      obtain ⟨m, hmM, hmq⟩ : ∃ m ∈ M, intHomologyMk S k m = intHomologyMk S k z :=
        Submodule.span_induction (p := fun y _ => ∃ m ∈ M, intHomologyMk S k m = y)
          (fun x hx => ⟨liftZ x, Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩, Classical.choose_spec (Submodule.Quotient.mk_surjective _ x)⟩)
          ⟨0, Submodule.zero_mem M, map_zero _⟩
          (fun _ _ _ _ ⟨m₁, h1, e1⟩ ⟨m₂, h2, e2⟩ => ⟨m₁ + m₂, Submodule.add_mem _ h1 h2, by rw [map_add, e1, e2]⟩)
          (fun c _ _ ⟨m, h1, e1⟩ => ⟨c • m, Submodule.smul_mem _ c h1, by rw [map_zsmul, e1]; rfl⟩) hmem
      have hdiff : z - m ∈ intBoundaries S k := (Submodule.Quotient.mk_eq_zero _).mp (by
        change intHomologyMk S k (z - m) = 0; rw [map_sub, hmq, sub_self])
      rw [show z = m + (z - m) by abel]; exact Submodule.add_mem_sup hmM hdiff
    have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
    let K : Submodule ℤ (intCycles S k) := M ⊓ intBoundaries S k
    have : Module.Finite ℤ K := by
      let K' : Submodule ℤ M := Submodule.comap M.subtype (intBoundaries S k)
      have : Module.Finite ℤ K' := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K')
      let fK : K' →ₗ[ℤ] K := { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let eK : K' ≃ₗ[ℤ] K := LinearEquiv.ofBijective fK
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : K => u.1) h)), fun ⟨z, hM, hB⟩ => ⟨⟨⟨z, hM⟩, hB⟩, rfl⟩⟩
      exact Module.Finite.equiv eK
    let res : (intCycles S k →ₗ[ℤ] ZMod p) →ₗ[ZMod p] (intBoundaries S k →ₗ[ℤ] ZMod p) :=
      { toFun := fun η => η.comp (intBoundaries S k).subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ρ : (intBoundaries S k →ₗ[ℤ] ZMod p) →ₗ[ZMod p] (K →ₗ[ℤ] ZMod p) :=
      { toFun := fun ψ => ψ.comp (Submodule.inclusion inf_le_right), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hker_le : LinearMap.ker ρ ≤ LinearMap.range res := fun ψ hψ => by
      have hψK : ∀ (u : intCycles S k) (_ : u ∈ M) (huB : u ∈ intBoundaries S k), ψ ⟨u, huB⟩ = 0 :=
        fun u huM huB => LinearMap.congr_fun hψ ⟨u, huM, huB⟩
      have hex : ∀ z : intCycles S k, ∃ m ∈ M, ∃ b ∈ intBoundaries S k, m + b = z :=
        fun z => Submodule.mem_sup.mp (hMB ▸ Submodule.mem_top : z ∈ M ⊔ intBoundaries S k)
      have hwd : ∀ (m₁ m₂ : intCycles S k) (_ : m₁ ∈ M) (_ : m₂ ∈ M) (b₁ b₂ : intCycles S k) (hb₁ : b₁ ∈ intBoundaries S k) (hb₂ : b₂ ∈ intBoundaries S k),
          m₁ + b₁ = m₂ + b₂ → ψ ⟨b₁, hb₁⟩ = ψ ⟨b₂, hb₂⟩ := fun m₁ m₂ hm₁ hm₂ b₁ b₂ hb₁ hb₂ heq => by
        have hsub : b₁ - b₂ = m₂ - m₁ := by rw [sub_eq_sub_iff_add_eq_add, add_comm b₁ m₁, heq, add_comm]
        have h0 := hψK (b₁ - b₂) (hsub ▸ Submodule.sub_mem _ hm₂ hm₁) (Submodule.sub_mem _ hb₁ hb₂)
        exact sub_eq_zero.mp (by rw [← map_sub]; exact h0)
      let η : intCycles S k →ₗ[ℤ] ZMod p :=
        { toFun := fun z => ψ ⟨(hex z).choose_spec.2.choose, (hex z).choose_spec.2.choose_spec.1⟩
          map_add' := fun z₁ z₂ => by
            let m₁ := (hex z₁).choose; let b₁ := (hex z₁).choose_spec.2.choose
            let m₂ := (hex z₂).choose; let b₂ := (hex z₂).choose_spec.2.choose
            let m₁₂ := (hex (z₁ + z₂)).choose; let b₁₂ := (hex (z₁ + z₂)).choose_spec.2.choose
            have h1 : m₁ + b₁ = z₁ := (hex z₁).choose_spec.2.choose_spec.2
            have h2 : m₂ + b₂ = z₂ := (hex z₂).choose_spec.2.choose_spec.2
            have h12 : m₁₂ + b₁₂ = z₁ + z₂ := (hex (z₁ + z₂)).choose_spec.2.choose_spec.2
            change ψ ⟨b₁₂, _⟩ = ψ ⟨b₁, _⟩ + ψ ⟨b₂, _⟩
            rw [← map_add]; exact hwd m₁₂ (m₁ + m₂) (hex (z₁ + z₂)).choose_spec.1
              (Submodule.add_mem _ (hex z₁).choose_spec.1 (hex z₂).choose_spec.1) b₁₂ (b₁ + b₂)
              (hex (z₁ + z₂)).choose_spec.2.choose_spec.1
              (Submodule.add_mem _ (hex z₁).choose_spec.2.choose_spec.1 (hex z₂).choose_spec.2.choose_spec.1)
              (by rw [h12, ← h1, ← h2]; abel)
          map_smul' := fun c z => by
            let m := (hex z).choose; let b := (hex z).choose_spec.2.choose
            let mc := (hex (c • z)).choose; let bc := (hex (c • z)).choose_spec.2.choose
            have hz : m + b = z := (hex z).choose_spec.2.choose_spec.2
            have hcz : mc + bc = c • z := (hex (c • z)).choose_spec.2.choose_spec.2
            change ψ ⟨bc, _⟩ = c • ψ ⟨b, _⟩
            rw [← map_zsmul]; exact hwd mc (c • m) (hex (c • z)).choose_spec.1
              (Submodule.smul_mem _ c (hex z).choose_spec.1) bc (c • b)
              (hex (c • z)).choose_spec.2.choose_spec.1
              (Submodule.smul_mem _ c (hex z).choose_spec.2.choose_spec.1)
              (by rw [hcz, ← hz, smul_add]) }
      refine ⟨η, LinearMap.ext fun ⟨b, hb⟩ => hwd _ 0 (hex b).choose_spec.1 (Submodule.zero_mem M) _ b
        (hex b).choose_spec.2.choose_spec.1 hb (by rw [(hex b).choose_spec.2.choose_spec.2, zero_add])⟩
    have : FiniteDimensional (ZMod p) (K →ₗ[ℤ] ZMod p) := finiteDimensional_homInt_zmodP inferInstance
    have : FiniteDimensional (ZMod p) ((intBoundaries S k →ₗ[ℤ] ZMod p) ⧸ LinearMap.ker ρ) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange ρ).symm
    have : FiniteDimensional (ZMod p) ((intBoundaries S k →ₗ[ℤ] ZMod p) ⧸ LinearMap.range res) :=
      Module.Finite.of_surjective (Submodule.factor hker_le) (Submodule.factor_surjective hker_le)
    let toQ_aux (α : modPCocycles p S (k + 1)) (hα : modPKronecker p S (k + 1) (modPCohomologyMk p S (k + 1) α) = 0) :
        intBoundaries S k →ₗ[ℤ] ZMod p :=
      { toFun := fun b => modPKroneckerChain p S (k + 1) α.1 (Classical.choose b.2)
        map_add' := fun b₁ b₂ => by
          have hdiff : Classical.choose (b₁ + b₂).2 - (Classical.choose b₁.2 + Classical.choose b₂.2) ∈ intCycles S (k + 1) := by
            change intBoundary S k _ = 0; rw [map_sub, map_add]
            have h1 : intBoundary S k (Classical.choose (b₁ + b₂).2) = b₁.1.1 + b₂.1.1 := congrArg Subtype.val (Classical.choose_spec (b₁ + b₂).2)
            have h2 : intBoundary S k (Classical.choose b₁.2) = b₁.1.1 := congrArg Subtype.val (Classical.choose_spec b₁.2)
            have h3 : intBoundary S k (Classical.choose b₂.2) = b₂.1.1 := congrArg Subtype.val (Classical.choose_spec b₂.2)
            rw [h1, h2, h3, sub_self]
          have h0 := LinearMap.congr_fun hα (intHomologyMk S (k + 1) ⟨_, hdiff⟩)
          change modPKroneckerChain p S (k + 1) α.1 (Classical.choose (b₁ + b₂).2 - (Classical.choose b₁.2 + Classical.choose b₂.2)) = 0 at h0
          rw [map_sub, map_add] at h0; exact sub_eq_zero.mp h0
        map_smul' := fun c b => by
          have hdiff : Classical.choose (c • b).2 - c • Classical.choose b.2 ∈ intCycles S (k + 1) := by
            change intBoundary S k _ = 0; rw [map_sub, map_zsmul]
            have h1 : intBoundary S k (Classical.choose (c • b).2) = c • b.1.1 := congrArg Subtype.val (Classical.choose_spec (c • b).2)
            have h2 : intBoundary S k (Classical.choose b.2) = b.1.1 := congrArg Subtype.val (Classical.choose_spec b.2)
            rw [h1, h2, sub_self]
          have h0 := LinearMap.congr_fun hα (intHomologyMk S (k + 1) ⟨_, hdiff⟩)
          change modPKroneckerChain p S (k + 1) α.1 (Classical.choose (c • b).2 - c • Classical.choose b.2) = 0 at h0
          rw [map_sub, map_zsmul] at h0; exact sub_eq_zero.mp h0 }
    have htoQ_wd : ∀ (α₁ α₂ : modPCocycles p S (k + 1)) (h₁ : modPKronecker p S (k + 1) (modPCohomologyMk p S (k + 1) α₁) = 0)
        (h₂ : modPKronecker p S (k + 1) (modPCohomologyMk p S (k + 1) α₂) = 0),
        modPCohomologyMk p S (k + 1) α₁ = modPCohomologyMk p S (k + 1) α₂ →
        (LinearMap.range res).mkQ (toQ_aux α₁ h₁) = (LinearMap.range res).mkQ (toQ_aux α₂ h₂) := by
      intro α₁ α₂ h₁ h₂ heq
      have hsub0 : modPCohomologyMk p S (k + 1) (α₁ - α₂) = 0 := by rw [map_sub, heq, sub_self]
      rcases (Submodule.Quotient.mk_eq_zero _).mp hsub0 with ⟨β, hβ⟩
      rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(modPKroneckerChain p S k β).comp (intCycles S k).subtype, LinearMap.ext fun b => ?_⟩
      change modPKroneckerChain p S k β b.1.1 = modPKroneckerChain p S (k + 1) α₁.1 (Classical.choose b.2) - modPKroneckerChain p S (k + 1) α₂.1 (Classical.choose b.2)
      have hβ' : modPCoboundary p S k β = α₁.1 - α₂.1 := congrArg Subtype.val hβ
      have hb : intBoundary S k (Classical.choose b.2) = b.1.1 := congrArg Subtype.val (Classical.choose_spec b.2)
      rw [← hb, ← modPKroneckerChain_boundary, hβ', show α₁.1 - α₂.1 = α₁.1 + (-1 : ZMod p) • α₂.1 by ext; simp [sub_eq_add_neg],
        modPKroneckerChain_add, modPKroneckerChain_smul]; ring
    let pickCoc (x : LinearMap.ker (modPKronecker p S (k + 1))) : modPCocycles p S (k + 1) :=
      Classical.choose (Submodule.Quotient.mk_surjective (modPCoboundaries p S (k + 1)) x.1)
    have hpick : ∀ x, modPCohomologyMk p S (k + 1) (pickCoc x) = x.1 := fun x =>
      Classical.choose_spec (Submodule.Quotient.mk_surjective (modPCoboundaries p S (k + 1)) x.1)
    have hpick0 : ∀ x, modPKronecker p S (k + 1) (modPCohomologyMk p S (k + 1) (pickCoc x)) = 0 := fun x => (hpick x).symm ▸ x.2
    let toQ : LinearMap.ker (modPKronecker p S (k + 1)) →ₗ[ZMod p] ((intBoundaries S k →ₗ[ℤ] ZMod p) ⧸ LinearMap.range res) :=
      { toFun := fun x => (LinearMap.range res).mkQ (toQ_aux (pickCoc x) (hpick0 x))
        map_add' := fun x y => by
          have hxy : modPCohomologyMk p S (k + 1) (pickCoc x + pickCoc y) = (x + y).1 := by rw [map_add, hpick x, hpick y]; rfl
          have hxy0 : modPKronecker p S (k + 1) (modPCohomologyMk p S (k + 1) (pickCoc x + pickCoc y)) = 0 := hxy.symm ▸ (x + y).2
          rw [← map_add]; refine (htoQ_wd (pickCoc (x + y)) (pickCoc x + pickCoc y) (hpick0 (x + y)) hxy0 ((hpick (x + y)).trans hxy.symm)).trans ?_
          exact congrArg (LinearMap.range res).mkQ (LinearMap.ext fun b => modPKroneckerChain_add p S (k + 1) (pickCoc x).1 (pickCoc y).1 _)
        map_smul' := fun c x => by
          have hcx : modPCohomologyMk p S (k + 1) (c • pickCoc x) = (c • x).1 := by rw [map_smul, hpick x]; rfl
          have hcx0 : modPKronecker p S (k + 1) (modPCohomologyMk p S (k + 1) (c • pickCoc x)) = 0 := hcx.symm ▸ (c • x).2
          rw [RingHom.id_apply, ← map_smul]; refine (htoQ_wd (pickCoc (c • x)) (c • pickCoc x) (hpick0 (c • x)) hcx0 ((hpick (c • x)).trans hcx.symm)).trans ?_
          exact congrArg (LinearMap.range res).mkQ (LinearMap.ext fun b => modPKroneckerChain_smul p S (k + 1) c (pickCoc x).1 _) }
    obtain ⟨rZ, hrZ⟩ := exists_cycles_retract_modp S k
    refine Module.Finite.of_injective toQ ((LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx => ?_))
    rcases (Submodule.Quotient.mk_eq_zero _).mp hx with ⟨η, hη⟩
    let β : ModPCochain p S k := fun σ => η (rZ (intSimplexChain S σ))
    have hβ_eval : ∀ w : IntChain S k, modPKroneckerChain p S k β w = η (rZ w) := fun w =>
      Finsupp.induction_linear w (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ c => by
        rw [modPKroneckerChain_single, show Finsupp.single σ c = c • intSimplexChain S σ by rw [intSimplexChain, Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, map_zsmul]
    apply Subtype.ext; change x.1 = 0; rw [← hpick x]; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext (funext fun τ => ?_)⟩
    change modPCoboundary p S k β τ = (pickCoc x).1 τ
    rw [← modPKroneckerChain_simplex p S (k + 1) (modPCoboundary p S k β) τ, modPKroneckerChain_boundary, hβ_eval]
    have hmem : (⟨intBoundary S k (intSimplexChain S τ), intBoundary_mem_cycles S k _⟩ : intCycles S k) ∈ intBoundaries S k := ⟨intSimplexChain S τ, rfl⟩
    rw [hrZ ⟨intBoundary S k (intSimplexChain S τ), intBoundary_mem_cycles S k _⟩]
    have hηb := LinearMap.congr_fun hη ⟨⟨intBoundary S k (intSimplexChain S τ), intBoundary_mem_cycles S k _⟩, hmem⟩
    change η ⟨intBoundary S k (intSimplexChain S τ), intBoundary_mem_cycles S k _⟩ =
      modPKroneckerChain p S (k + 1) (pickCoc x).1 (Classical.choose hmem) at hηb
    rw [hηb]
    have hdiff : Classical.choose hmem - intSimplexChain S τ ∈ intCycles S (k + 1) := by
      have hch : intBoundary S k (Classical.choose hmem) = intBoundary S k (intSimplexChain S τ) :=
        congrArg Subtype.val (Classical.choose_spec hmem)
      change intBoundary S k _ = 0; rw [map_sub, hch, sub_self]
    have h0 := LinearMap.congr_fun (hpick0 x) (intHomologyMk S (k + 1) ⟨_, hdiff⟩)
    change modPKroneckerChain p S (k + 1) (pickCoc x).1 (Classical.choose hmem - intSimplexChain S τ) = 0 at h0
    rw [map_sub, modPKroneckerChain_simplex] at h0; exact sub_eq_zero.mp h0

end ModPFiniteDim

/-! ### 2. Double-Cover Transfer and Odd-Primary Acyclicity of `ℝℙ^d` -/

section RealProjModP

private lemma sphere_inner_pos_of_close {d : ℕ} {x y₁ y₂ : SmoothSphere d} (h1 : (3 / 4 : ℝ) < inner ℝ x.1 y₁.1) (h2 : (3 / 4 : ℝ) < inner ℝ x.1 y₂.1) : 0 < inner ℝ y₁.1 y₂.1 := by
  have hx := norm_eq_of_mem_sphere x; have hy1 := norm_eq_of_mem_sphere y₁; have hy2 := norm_eq_of_mem_sphere y₂
  have hsq1 : ‖y₁.1 - x.1‖ ^ 2 = 2 - 2 * inner ℝ x.1 y₁.1 := by rw [norm_sub_sq_real, hy1, hx, real_inner_comm]; ring
  have hsq2 : ‖y₂.1 - x.1‖ ^ 2 = 2 - 2 * inner ℝ x.1 y₂.1 := by rw [norm_sub_sq_real, hy2, hx, real_inner_comm]; ring
  have hpar : ‖y₁.1 - y₂.1‖ ^ 2 + ‖(y₁.1 - x.1) + (y₂.1 - x.1)‖ ^ 2 = 2 * ‖y₁.1 - x.1‖ ^ 2 + 2 * ‖y₂.1 - x.1‖ ^ 2 := by
    rw [show y₁.1 - y₂.1 = (y₁.1 - x.1) - (y₂.1 - x.1) by abel, norm_sub_sq_real, norm_add_sq_real]; ring
  have h12 : ‖y₁.1 - y₂.1‖ ^ 2 = 2 - 2 * inner ℝ y₁.1 y₂.1 := by rw [norm_sub_sq_real, hy1, hy2]; ring
  nlinarith [sq_nonneg ‖(y₁.1 - x.1) + (y₂.1 - x.1)‖]

private lemma rp_local_section {d : ℕ} (x : SmoothSphere d) :
    let U : Set (SmoothSphere d) := {y | 0 < inner ℝ x.1 y.1}
    let V : Set (RealProjManifold d) := rpProj d '' U
    IsOpen V ∧ ∃ s : V → SmoothSphere d, Continuous s ∧
      (∀ p : V, rpProj d (s p) = p.1 ∧ 0 < inner ℝ x.1 (s p).1) := by
  intro U V
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hV_open : IsOpen V := isOpenMap_rpProj d U hU_open
  have hbij : Function.Bijective (fun y : U => (⟨rpProj d y.1, ⟨y.1, y.2, rfl⟩⟩ : V)) := by
    refine ⟨fun y₁ y₂ h => Subtype.ext ?_, fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩
    rcases rpProj_eq_iff.mp (congrArg Subtype.val h) with heq | hneg
    · exact heq
    · have h1 : 0 < inner ℝ x.1 y₁.1 := y₁.2; have h2 : 0 < inner ℝ x.1 y₂.1 := y₂.2
      rw [hneg] at h1; change 0 < inner ℝ x.1 (-y₂.1) at h1; rw [inner_neg_right] at h1; linarith
  have hopen : IsOpenMap (fun y : U => (⟨rpProj d y.1, ⟨y.1, y.2, rfl⟩⟩ : V)) := by
    intro W hW; rcases isOpen_induced_iff.mp hW with ⟨W', hW', rfl⟩
    refine isOpen_induced_iff.mpr ⟨rpProj d '' (W' ∩ U), isOpenMap_rpProj d _ (hW'.inter hU_open), ?_⟩
    ext ⟨p, hp⟩; refine ⟨fun ⟨y, ⟨hW'y, hyU⟩, hpy⟩ => ⟨⟨y, hyU⟩, hW'y, Subtype.ext hpy⟩,
      fun ⟨⟨y, hyU⟩, hW'y, hpy⟩ => ⟨y, ⟨hW'y, hyU⟩, congrArg Subtype.val hpy⟩⟩
  let e := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    (((continuous_rpProj d).comp continuous_subtype_val).subtype_mk _) hopen
  exact ⟨hV_open, fun p => (e.symm p).1, continuous_subtype_val.comp e.symm.continuous, fun p =>
    ⟨congrArg Subtype.val (e.apply_symm_apply p), (e.symm p).2⟩⟩

private lemma rp_simplex_lift {d q : ℕ} (σ : C(stdSimplex ℝ (Fin (q + 1)), RealProjManifold d)) :
    ∃ τ : C(stdSimplex ℝ (Fin (q + 1)), SmoothSphere d), ∀ t, rpProj d (τ t) = σ t := by
  let Δ := stdSimplex ℝ (Fin (q + 1))
  have : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (q + 1)))
  let t₀ : Δ := stdSimplex.vertex 0
  let H : unitInterval × Δ → Δ := fun st =>
    ⟨(1 - (st.1 : ℝ)) • t₀.1 + (st.1 : ℝ) • st.2.1,
      (convex_stdSimplex ℝ (Fin (q + 1))) t₀.2 st.2.2 (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring)⟩
  have hH_cont : Continuous H := Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))) _
  let V' (x : SmoothSphere d) : Set (RealProjManifold d) := rpProj d '' Set.ofPred fun y : SmoothSphere d => (3 / 4 : ℝ) < inner ℝ x.1 y.1
  have hV'_open : ∀ x, IsOpen (V' x) := fun x =>
    isOpenMap_rpProj d _ (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val))
  have hcov : (Set.univ : Set (unitInterval × Δ)) ⊆ ⋃ x : SmoothSphere d, (σ ∘ H) ⁻¹' V' x := fun st _ => by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective (σ (H st))
    exact Set.mem_iUnion.mpr ⟨x, x, by change (3 / 4 : ℝ) < inner ℝ x.1 x.1; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]; norm_num, hx⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => (hV'_open x).preimage (σ.continuous.comp hH_cont)) hcov
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hδ_pos) hN
  have hstep_lt : (1 : ℝ) / N < δ := (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ_pos).mp hN |>.trans_eq (mul_comm _ _))
  let sPt (k : ℕ) (hk : k ≤ N) : unitInterval :=
    ⟨(k : ℝ) / N, div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hind : ∀ k (hk : k ≤ N), ∃ τ : C(Δ, SmoothSphere d), ∀ t, rpProj d (τ t) = σ (H (sPt k hk, t)) := by
    intro k; induction k with
    | zero =>
      intro hk; obtain ⟨y₀, hy₀⟩ := Quotient.mk_surjective (σ t₀)
      refine ⟨⟨fun _ => y₀, continuous_const⟩, fun t => hy₀.trans (congrArg σ (Subtype.ext ?_))⟩
      dsimp only [H, sPt]; simp
    | succ k ih =>
      intro hk
      obtain ⟨τk, hτk⟩ := ih (Nat.le_of_succ_le hk)
      have hpos_lift : ∀ t : Δ, ∃! y : SmoothSphere d, rpProj d y = σ (H (sPt (k + 1) hk, t)) ∧ 0 < inner ℝ (τk t).1 y.1 := fun t => by
        obtain ⟨x, hx⟩ := hleb (sPt k (Nat.le_of_succ_le hk), t) trivial
        have h1 : σ (H (sPt k (Nat.le_of_succ_le hk), t)) ∈ V' x := hx (Metric.mem_ball_self hδ_pos)
        have h2 : σ (H (sPt (k + 1) hk, t)) ∈ V' x := hx (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
          refine ⟨?_, hδ_pos⟩
          rw [Subtype.dist_eq, Real.dist_eq]; dsimp only [sPt]
          rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hN_pos)]; exact hstep_lt)
        rcases h1 with ⟨y₁, hy₁, hpy₁⟩; rcases h2 with ⟨y₂, hy₂, hpy₂⟩
        have hinner := sphere_inner_pos_of_close hy₁ hy₂
        rcases rpProj_eq_iff.mp ((hτk t).trans hpy₁.symm) with hpos | hneg
        · refine ⟨y₂, ⟨hpy₂, hpos ▸ hinner⟩, fun y ⟨hy, hyin⟩ => ?_⟩
          rcases rpProj_eq_iff.mp (hy.trans hpy₂.symm) with hy' | hyn
          · exact hy'
          · rw [hpos, hyn] at hyin; change 0 < inner ℝ y₁.1 (-y₂.1) at hyin; rw [inner_neg_right] at hyin; linarith
        · refine ⟨-y₂, ⟨(rpProj_neg d y₂).trans hpy₂, by rw [hneg]; change 0 < inner ℝ (-y₁.1) (-y₂.1); rw [inner_neg_neg]; exact hinner⟩, fun y ⟨hy, hyin⟩ => ?_⟩
          rcases rpProj_eq_iff.mp (hy.trans hpy₂.symm) with hy' | hyn
          · rw [hneg, hy'] at hyin; change 0 < inner ℝ (-y₁.1) y₂.1 at hyin; rw [inner_neg_left] at hyin; linarith
          · exact hyn
      let τ1 : Δ → SmoothSphere d := fun t => (hpos_lift t).choose
      have hτ1_spec : ∀ t, rpProj d (τ1 t) = σ (H (sPt (k + 1) hk, t)) ∧ 0 < inner ℝ (τk t).1 (τ1 t).1 :=
        fun t => (hpos_lift t).choose_spec.1
      have hτ1_cont : Continuous τ1 := continuous_iff_continuousAt.mpr fun t₀ => by
        obtain ⟨hV_open, s, hs_cont, hs_spec⟩ := rp_local_section (τ1 t₀)
        let f : Δ → RealProjManifold d := fun t => σ (H (sPt (k + 1) hk, t))
        have hf_cont : Continuous f := σ.continuous.comp (hH_cont.comp (continuous_const.prodMk continuous_id))
        let W₁ : Set Δ := f ⁻¹' (rpProj d '' Set.ofPred fun y : SmoothSphere d => 0 < inner ℝ (τ1 t₀).1 y.1)
        have hW₁_open : IsOpen W₁ := hV_open.preimage hf_cont
        have ht₀_W₁ : t₀ ∈ W₁ := ⟨τ1 t₀, by change (0 : ℝ) < inner ℝ (τ1 t₀).1 (τ1 t₀).1; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (τ1 t₀)]; norm_num, (hτ1_spec t₀).1⟩
        let g : W₁ → SmoothSphere d := fun w => s ⟨f w.1, w.2⟩
        have hg_cont : Continuous g := hs_cont.comp ((hf_cont.comp continuous_subtype_val).subtype_mk _)
        have hW₂_open : IsOpen (Set.ofPred fun w : W₁ => 0 < inner ℝ (τk w.1).1 (g w).1) :=
          isOpen_lt continuous_const ((continuous_subtype_val.comp (τk.continuous.comp continuous_subtype_val)).inner
            (continuous_subtype_val.comp hg_cont))
        have ht₀_W₂ : (⟨t₀, ht₀_W₁⟩ : W₁) ∈ Set.ofPred fun w : W₁ => 0 < inner ℝ (τk w.1).1 (g w).1 := by
          have hg0 : g ⟨t₀, ht₀_W₁⟩ = τ1 t₀ := by
            rcases rpProj_eq_iff.mp ((hs_spec ⟨f t₀, ht₀_W₁⟩).1.trans (hτ1_spec t₀).1.symm) with h | h
            · exact h
            · have := (hs_spec ⟨f t₀, ht₀_W₁⟩).2; rw [h] at this; change 0 < inner ℝ (τ1 t₀).1 (-(τ1 t₀).1) at this
              rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at this; linarith
          change 0 < inner ℝ (τk t₀).1 (g ⟨t₀, ht₀_W₁⟩).1; rw [hg0]; exact (hτ1_spec t₀).2
        rcases isOpen_induced_iff.mp hW₂_open with ⟨U₂, hU₂_open, hU₂_eq⟩
        have hnhds : W₁ ∩ U₂ ∈ nhds t₀ := (hW₁_open.inter hU₂_open).mem_nhds ⟨ht₀_W₁, by
          have : (⟨t₀, ht₀_W₁⟩ : W₁) ∈ Subtype.val ⁻¹' U₂ := hU₂_eq.symm ▸ ht₀_W₂; exact this⟩
        have hcont_on : ContinuousOn τ1 (W₁ ∩ U₂) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact (hg_cont.comp (continuous_subtype_val.subtype_mk fun w : ↥(W₁ ∩ U₂) => w.2.1)).congr fun w =>
            ((hpos_lift w.1).choose_spec.2 (g ⟨w.1, w.2.1⟩) ⟨(hs_spec ⟨f w.1, w.2.1⟩).1, by
              have : (⟨w.1, w.2.1⟩ : W₁) ∈ Set.ofPred fun u : W₁ => 0 < inner ℝ (τk u.1).1 (g u).1 := hU₂_eq ▸ w.2.2; exact this⟩)
        exact hcont_on.continuousAt hnhds
      exact ⟨⟨τ1, hτ1_cont⟩, fun t => (hτ1_spec t).1⟩
  obtain ⟨τN, hτN⟩ := hind N le_rfl
  refine ⟨τN, fun t => (hτN t).trans (congrArg σ (Subtype.ext ?_))⟩
  change (1 - (N : ℝ) / N) • t₀.1 + ((N : ℝ) / N) • t.1 = t.1; rw [div_self hN_pos.ne']; simp

private lemma rp_simplex_lift_unique {d q : ℕ} {τ₁ τ₂ : C(stdSimplex ℝ (Fin (q + 1)), SmoothSphere d)}
    (h : ∀ t, rpProj d (τ₁ t) = rpProj d (τ₂ t)) : τ₂ = τ₁ ∨ τ₂ = ⟨fun t => -τ₁ t, continuous_neg.comp τ₁.continuous⟩ := by
  let S₁ : Set (stdSimplex ℝ (Fin (q + 1))) := {t | τ₂ t = τ₁ t}
  let S₂ : Set (stdSimplex ℝ (Fin (q + 1))) := {t | τ₂ t = -τ₁ t}
  have hS₁ : IsClosed S₁ := isClosed_eq τ₂.continuous τ₁.continuous
  have hS₂ : IsClosed S₂ := isClosed_eq τ₂.continuous (continuous_neg.comp τ₁.continuous)
  have hcov : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall fun t => (rpProj_eq_iff.mp (h t)).imp Eq.symm (fun h' => neg_eq_iff_eq_neg.mp h'.symm)
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun t h1 h2 =>
    antipodalSphereDiffeomorph_fixedPointFree d (τ₁ t) ((h2 : τ₂ t = -τ₁ t).symm.trans (h1 : τ₂ t = τ₁ t))
  have : ConnectedSpace (stdSimplex ℝ (Fin (q + 1))) :=
    isConnected_iff_connectedSpace.mp ((convex_stdSimplex ℝ (Fin (q + 1))).isConnected ⟨(stdSimplex.vertex 0).1, (stdSimplex.vertex 0).2⟩)
  have h1open : IsOpen S₁ := by
    rw [show S₁ = S₂ᶜ from (Disjoint.subset_compl_right hdisj).antisymm fun t ht => (hcov ▸ Set.mem_univ t : t ∈ S₁ ∪ S₂).resolve_right ht]
    exact hS₂.isOpen_compl
  rcases isClopen_iff.mp ⟨hS₁, h1open⟩ with hbot | htop
  · right; exact ContinuousMap.ext fun t => (hcov ▸ Set.mem_univ t : t ∈ S₁ ∪ S₂).resolve_left (by rw [hbot]; exact Set.notMem_empty t)
  · left; exact ContinuousMap.ext fun t => by change t ∈ S₁; rw [htop]; trivial

theorem modPTopCohomology_smoothSphere_ne_subsingleton (p : ℕ) [Fact (Nat.Prime p)] (d : ℕ) (hd : 1 ≤ d)
    {q : ℕ} (hq0 : q ≠ 0) (hqd : q ≠ d) : Subsingleton (ModPTopCohomology p (SmoothSphere d) q) := by
  have he : SmoothSphere d ≃ₜ Sphere d := smoothSphereHomeomorphSphere d
  have hsub : Subsingleton (IntTopCohomology (SmoothSphere d) q) := intTopCohomology_smoothSphere_ne_subsingleton d hd hq0 hqd
  refine modPCohomology_subsingleton_of_int p (topSSet (SmoothSphere d)) q hsub fun y hy => ?_
  by_cases hq1 : q + 1 = d
  · subst hq1
    have hprev_free : q + 1 = 0 ∨ Module.Free ℤ (IntTopRelHomology (Sphere (q + 1)) ∅ q) := by
      right; let eEmpty := intTopRelHomologyEmptyEquiv (Sphere (q + 1)) q
      rcases (intTopHomology_sphere (q + 1)).2 hd with ⟨⟨e0⟩, _, hvan⟩
      by_cases hq' : q = 0
      · subst hq'; exact Module.Free.of_equiv (eEmpty.trans e0).symm
      · have := eEmpty.toEquiv.subsingleton_congr.mpr (hvan q hq' (by omega)); exact Module.Free.of_subsingleton ℤ _
    have hbij := intRelKronecker_bijective_of_prev_free (topSSet (Sphere (q + 1))) (subspaceSubcomplex _ ∅) (q + 1) hprev_free
    have hbot : (⊥ : (topSSet (Sphere (q + 1))).Subcomplex) = subspaceSubcomplex (Sphere (q + 1)) ∅ :=
      le_antisymm bot_le fun _ _ hσ => False.elim (hσ ⟨stdSimplex.vertex 0, rfl⟩)
    let eC : IntTopCohomology (Sphere (q + 1)) (q + 1) ≃ₗ[ℤ] IntTopRelCohomology (Sphere (q + 1)) ∅ (q + 1) :=
      (intRelCohomologyBotEquiv (topSSet (Sphere (q + 1))) (q + 1)).symm.trans (intRelCohomologySubCast hbot (q + 1))
    have eH : IntTopCohomology (SmoothSphere (q + 1)) (q + 1) ≃ₗ[ℤ] (IntTopRelHomology (Sphere (q + 1)) ∅ (q + 1) →ₗ[ℤ] ℤ) :=
      ((intTopCohomologyEquivOfHomeomorph he (q + 1)).symm.trans eC).trans (LinearEquiv.ofBijective _ hbij)
    apply eH.injective; rw [map_zero]; apply LinearMap.ext; intro z
    have h0 := LinearMap.congr_fun (by rw [← map_zsmul, hy, map_zero] : (p : ℤ) • eH y = 0) z
    exact (mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  · exact (intTopCohomology_smoothSphere_ne_subsingleton d hd (Nat.succ_ne_zero q) hq1).elim y 0

private def rpLiftS (d k : ℕ) (σ : (topSSet (RealProjManifold d)) _⦋k⦌) : (topSSet (SmoothSphere d)) _⦋k⦌ :=
  ((TopCat.of (SmoothSphere d)).toSSetObjEquiv (op ⦋k⦌)).symm
    (Classical.choose (rp_simplex_lift ((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋k⦌) σ)))

private lemma rpLiftS_proj (d k : ℕ) (σ : (topSSet (RealProjManifold d)) _⦋k⦌) :
    (topSSetMap (⟨rpProj d, continuous_rpProj d⟩ : C(SmoothSphere d, RealProjManifold d))).app (op ⦋k⦌) (rpLiftS d k σ) = σ :=
  ((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋k⦌)).injective (ContinuousMap.ext fun t =>
    Classical.choose_spec (rp_simplex_lift ((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋k⦌) σ)) t)

private lemma rpTransfer_indep (p d k : ℕ) (α : ModPCochain p (topSSet (SmoothSphere d)) k)
    (σ : (topSSet (RealProjManifold d)) _⦋k⦌) (τ : (topSSet (SmoothSphere d)) _⦋k⦌)
    (hτ : (topSSetMap (⟨rpProj d, continuous_rpProj d⟩ : C(SmoothSphere d, RealProjManifold d))).app (op ⦋k⦌) τ = σ) :
    let negS : C(SmoothSphere d, SmoothSphere d) := ⟨fun x => -x, continuous_neg⟩
    α (rpLiftS d k σ) + α ((topSSetMap negS).app (op ⦋k⦌) (rpLiftS d k σ)) = α τ + α ((topSSetMap negS).app (op ⦋k⦌) τ) := by
  intro negS
  have hpt : ∀ t, rpProj d (((TopCat.of (SmoothSphere d)).toSSetObjEquiv (op ⦋k⦌) (rpLiftS d k σ)) t) =
      rpProj d (((TopCat.of (SmoothSphere d)).toSSetObjEquiv (op ⦋k⦌) τ) t) := fun t =>
    (congrArg (fun u => ((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋k⦌) u) t) (rpLiftS_proj d k σ)).trans
      (congrArg (fun u => ((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋k⦌) u) t) hτ).symm
  rcases rp_simplex_lift_unique hpt with heq | hneg
  · rw [((TopCat.of (SmoothSphere d)).toSSetObjEquiv (op ⦋k⦌)).injective heq]
  · have hτ' : τ = (topSSetMap negS).app (op ⦋k⦌) (rpLiftS d k σ) := ((TopCat.of (SmoothSphere d)).toSSetObjEquiv (op ⦋k⦌)).injective hneg
    have hnn : (topSSetMap negS).app (op ⦋k⦌) τ = rpLiftS d k σ := ((TopCat.of (SmoothSphere d)).toSSetObjEquiv (op ⦋k⦌)).injective
      (ContinuousMap.ext fun t => by rw [hτ']; change -(-( _ )) = _; exact neg_neg _)
    rw [hnn, hτ', add_comm]

private lemma sset_map_δ {S T : SSet.{0}} (f : S ⟶ T) {k : ℕ} (i : Fin (k + 2)) (x : S _⦋k + 1⦌) :
    f.app (op ⦋k⦌) (S.δ i x) = T.δ i (f.app (op ⦋k + 1⦌) x) :=
  ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) x

/-- **Odd-primary acyclicity of `ℝℙ^d`:** for every odd prime `p`, `H^q(ℝℙ^d; 𝔽_p) = 0` for
`q ∉ {0, d}`. -/
theorem realProj_modP_acyclic (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (d : ℕ) (hd : 1 ≤ d)
    {q : ℕ} (hq0 : q ≠ 0) (hqd : q ≠ d) : Subsingleton (ModPTopCohomology p (RealProjManifold d) q) := by
  let π : C(SmoothSphere d, RealProjManifold d) := ⟨rpProj d, continuous_rpProj d⟩
  let negS : C(SmoothSphere d, SmoothSphere d) := ⟨fun x => -x, continuous_neg⟩
  let trCochain (k : ℕ) : ModPCochain p (topSSet (SmoothSphere d)) k →ₗ[ZMod p] ModPCochain p (topSSet (RealProjManifold d)) k :=
    { toFun := fun α σ => α (rpLiftS d k σ) + α ((topSSetMap negS).app (op ⦋k⦌) (rpLiftS d k σ))
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have htr_d : ∀ (k : ℕ) (α : ModPCochain p (topSSet (SmoothSphere d)) k),
      trCochain (k + 1) (modPCoboundary p (topSSet (SmoothSphere d)) k α) =
        modPCoboundary p (topSSet (RealProjManifold d)) k (trCochain k α) := fun k α => funext fun σ => by
    dsimp only [trCochain, LinearMap.coe_mk, AddHom.coe_mk]
    rw [modPCoboundary_apply, modPCoboundary_apply, modPCoboundary_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add]; congr 1
    rw [← sset_map_δ (topSSetMap negS) i (rpLiftS d (k + 1) σ)]
    exact (rpTransfer_indep p d k α _ _ ((sset_map_δ (topSSetMap π) i (rpLiftS d (k + 1) σ)).trans
      (congrArg ((topSSet (RealProjManifold d)).δ i) (rpLiftS_proj d (k + 1) σ)))).symm
  have htr_pi : ∀ k β, trCochain k (modPCochainMap p (topSSetMap π) k β) = (2 : ZMod p) • β := fun k β => funext fun σ => by
    change β ((topSSetMap π).app (op ⦋k⦌) (rpLiftS d k σ)) + β ((topSSetMap π).app (op ⦋k⦌) ((topSSetMap negS).app (op ⦋k⦌) (rpLiftS d k σ))) = (2 : ZMod p) * β σ
    have hneg : (topSSetMap π).app (op ⦋k⦌) ((topSSetMap negS).app (op ⦋k⦌) (rpLiftS d k σ)) = σ :=
      (((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋k⦌)).injective (ContinuousMap.ext fun _ => rpProj_neg d _)).trans (rpLiftS_proj d k σ)
    rw [rpLiftS_proj, hneg, two_mul]
  let trCoh : ModPTopCohomology p (SmoothSphere d) q →ₗ[ZMod p] ModPTopCohomology p (RealProjManifold d) q :=
    Submodule.mapQ _ _ ((trCochain q).restrict fun α hα => by change modPCoboundary p _ q _ = 0; rw [← htr_d, show modPCoboundary p _ q α = 0 from hα, map_zero])
      (by cases q with
        | zero => exact (hq0 rfl).elim
        | succ k => rintro _ ⟨β, rfl⟩; exact ⟨trCochain k β, Subtype.ext (htr_d k β).symm⟩)
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  have hinj : Function.Injective (modPTopCohomologyMap p π q) := fun x y hxy => by
    have hcomp : ∀ z, trCoh (modPTopCohomologyMap p π q z) = (2 : ZMod p) • z := fun z =>
      Quotient.inductionOn' z fun α => congrArg (modPCohomologyMk p _ q) (Subtype.ext (htr_pi q α.1))
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [← hcomp, map_sub, hxy, sub_self, map_zero] : (2 : ZMod p) • (x - y) = 0)).resolve_left h2)
  have := modPTopCohomology_smoothSphere_ne_subsingleton p d hd hq0 hqd
  exact ⟨fun _ _ => hinj (Subsingleton.elim _ _)⟩

theorem smoothSphere_joined {d : ℕ} (hd : 1 ≤ d) (x y : SmoothSphere d) : Joined x y := by
  have hnorm_arc : ∀ a b : SmoothSphere d, a ≠ -b → Joined a b := fun a b hab => by
    have hnz : ∀ t : unitInterval, (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 ≠ 0 := fun t h0 => by
      have ha : ‖a.1‖ = 1 := norm_eq_of_mem_sphere a; have hb : ‖b.1‖ = 1 := norm_eq_of_mem_sphere b
      have h1 : (1 - (t : ℝ)) • a.1 = -((t : ℝ) • b.1) := eq_neg_of_add_eq_zero_left h0
      have hnorm := congrArg norm h1
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1, ha, hb, mul_one, mul_one] at hnorm
      have ht : (t : ℝ) = 1 / 2 := by linarith
      rw [ht] at h1
      have : a.1 = -b.1 := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num at h1; simpa [smul_neg] using h1)
      exact hab (Subtype.ext this)
    have hmem : ∀ t : unitInterval, ‖(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1‖⁻¹ • ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun t => by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz t))]
    have hlin : Continuous fun t : unitInterval => (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add (continuous_subtype_val.smul continuous_const)
    refine ⟨⟨⟨fun t => ⟨_, hmem t⟩, Continuous.subtype_mk ((hlin.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hnz t)).smul hlin) hmem⟩,
      Subtype.ext (by simp [norm_eq_of_mem_sphere a]), Subtype.ext (by simp [norm_eq_of_mem_sphere b])⟩⟩
  by_cases h : x ≠ -y
  · exact hnorm_arc x y h
  · push Not at h
    let e0 : SmoothSphere d := smoothSphereBasepoint d
    let e1 : SmoothSphere d := ⟨EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ), by simp⟩
    have hne01 : (0 : Fin (d + 1)) ≠ ⟨1, by omega⟩ := fun h' => Nat.zero_ne_one (congrArg Fin.val h')
    have he01 : e0 ≠ e1 := fun heq => by have h0 := congrArg (fun u : SmoothSphere d => u.1 0) heq; simp [e0, e1, smoothSphereBasepoint, hne01] at h0
    have he01' : e0 ≠ -e1 := fun heq => by have h0 := congrArg (fun u : SmoothSphere d => u.1 0) heq; simp [e0, e1, smoothSphereBasepoint, hne01] at h0
    by_cases hx0 : x = e0 ∨ x = -e0
    · rcases hx0 with rfl | rfl
      · exact (hnorm_arc e0 e1 he01').trans (hnorm_arc e1 y (by rw [neg_eq_iff_eq_neg.mp h.symm, neg_neg]; exact he01.symm))
      · exact (hnorm_arc (-e0) e1 (fun h' => he01 (neg_inj.mp h'))).trans (hnorm_arc e1 y (by rw [neg_inj.mp h.symm]; exact fun h' => he01' (neg_eq_iff_eq_neg.mp h'.symm)))
    · push Not at hx0; exact (hnorm_arc x e0 hx0.2).trans (hnorm_arc e0 y (fun h' => hx0.1 (h.trans h'.symm)))

/-- `H^0(ℝℙ^d; 𝔽_p) ≃ₗ[ZMod p] ZMod p` for `d ≥ 1` (since `ℝℙ^d` is path-connected). -/
def realProj_modP_zero_equiv (p : ℕ) [Fact (Nat.Prime p)] (d : ℕ) (hd : 1 ≤ d) :
    ModPTopCohomology p (RealProjManifold d) 0 ≃ₗ[ZMod p] ZMod p := by
  let σ₀ : (topSSet (RealProjManifold d)) _⦋0⦌ :=
    ((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => rpBasepoint d, continuous_const⟩
  refine LinearEquiv.ofLinearMap
    (Submodule.liftQ _ { toFun := fun α => α.1 σ₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } (by simp [modPCoboundaries]))
    (LinearMap.toSpanSingleton (ZMod p) _ (modPCohomologyOne p (topSSet (RealProjManifold d))))
    (LinearMap.ext fun c => by change c * (1 : ZMod p) = c; rw [mul_one])
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p _ 0) (Subtype.ext (funext fun σ => ?_)))
  let pt : RealProjManifold d := ((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplex.vertex 0)
  obtain ⟨y, hy⟩ := Quotient.mk_surjective pt
  obtain ⟨γs⟩ := smoothSphere_joined hd (smoothSphereBasepoint d) y
  let γ : Path (rpBasepoint d) pt :=
    ⟨⟨fun t => rpProj d (γs t), (continuous_rpProj d).comp γs.continuous⟩,
      congrArg (rpProj d) γs.source, (congrArg (rpProj d) γs.target).trans hy⟩
  let τ : (topSSet (RealProjManifold d)) _⦋1⦌ :=
    ((TopCat.of (RealProjManifold d)).toSSetObjEquiv (op ⦋1⦌)).symm
      ⟨fun t => γ ⟨t.1 1, (t.2.1 1), by have := t.2.2; rw [Fin.sum_univ_two] at this; linarith [t.2.1 0]⟩,
       γ.continuous.comp (Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _)⟩
  have h0 : modPCoboundary p _ 0 α.1 τ = 0 := congrFun α.2 τ
  rw [modPCoboundary_apply, Fin.sum_univ_two] at h0; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, one_mul] at h0
  have hsucc : ∀ (i : Fin 2) (u : stdSimplex ℝ (Fin 1)), (stdSimplex.map i.succAbove u).1 i = 0 := fun i u => by
    change FunOnFinite.linearMap ℝ ℝ i.succAbove u.1 i = 0; rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.mp hj).2 (Fin.succAbove_ne i j)
  have hd0 : (topSSet (RealProjManifold d)).δ 0 τ = σ := ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun u => by
    rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
    have hs : (stdSimplex.map (0 : Fin 2).succAbove u).1 1 = 1 := by have hsum := (stdSimplex.map (0 : Fin 2).succAbove u).2.2; rw [Fin.sum_univ_two, hsucc 0 u] at hsum; linarith
    have hu : u = stdSimplex.vertex 0 := Subtype.ext (funext fun i => by fin_cases i; simpa [Fin.sum_univ_one] using u.2.2)
    exact (congrArg γ (Subtype.ext hs)).trans (γ.target.trans (by rw [hu])))
  have hd1 : (topSSet (RealProjManifold d)).δ 1 τ = σ₀ := ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun u => by
    rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]; exact (congrArg γ (Subtype.ext (hsucc 1 u))).trans γ.source)
  rw [hd0, hd1] at h0; change α.1 σ₀ * (1 : ZMod p) = α.1 σ; rw [mul_one]; exact (add_neg_eq_zero.mp h0).symm

end RealProjModP

/-- Concrete non-vacuous sanity check at `p = 3`: `H^1(ℝℙ^3; 𝔽_3) = 0` and
`H^0(ℝℙ^3; 𝔽_3) ≃ₗ 𝔽_3`. -/
theorem modPRealProj_sanity :
    Subsingleton (ModPTopCohomology 3 (RealProjManifold 3) 1) ∧
    Nonempty (ModPTopCohomology 3 (RealProjManifold 3) 0 ≃ₗ[ZMod 3] ZMod 3) :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ⟨realProj_modP_acyclic 3 (by decide) 3 (by omega) (by decide) (by decide),
   ⟨realProj_modP_zero_equiv 3 3 (by omega)⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.ModPTopology
