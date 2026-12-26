/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.RealIntersectionForm
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.DeRhamTheorem

/-!
# Real Cohomology Universal Coefficient Bridge

Connects base-changed integral cohomology `ℝ ⊗_ℤ H^k(M; ℤ)`, real singular cohomology
`H^k_{sing}(M; ℝ)`, and de Rham cohomology `H^k_{dR}(M)`:

1. **Unconditional real Kronecker isomorphism (`realKronecker`, `realKronecker_bijective`):**
   for every simplicial set `S` and degree `k`, evaluation on integral cycles yields an
   `ℝ`-linear isomorphism `H^k(S; ℝ) ≃ₗ[ℝ] Hom_ℤ(H_k(S; ℤ), ℝ)`.
2. **Real singular cup product (`realCochainCup`, `realCup`):** signed Alexander–Whitney cup
   product on `RealCohomology S` obeying the graded Leibniz rule.
3. **Universal coefficient base-change isomorphism (`intTensorRealToRealSingular`,
   `intTensorRealToRealSingular_bijective`):** for every compact Hausdorff topological
   `d`-manifold `M`, `ℝ ⊗_ℤ H^k(M; ℤ) ≃ₗ[ℝ] H^k_{sing}(M; ℝ)`, compatible with cup products
   and Kronecker evaluation, and composing with `deRhamEquiv` to give
   `deRhamEquivIntTensorReal : H^k_{dR}(M) ≃ₗ[ℝ] ℝ ⊗_ℤ H^k(M; ℤ)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology Manifold IsManifold
open scoped BigOperators TensorProduct ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality Mod2CapProduct IntegralCohomology Generators

/-! ### 1. Unconditional Real Kronecker Isomorphism `H^n(S; ℝ) ≃ₗ[ℝ] Hom_ℤ(H_n(S; ℤ), ℝ)` -/

/-- Chain-level real Kronecker evaluation pairing `C^n(S; ℝ) →ₗ[ℝ] C_n(S; ℤ) →ₗ[ℤ] ℝ`. -/
def realKroneckerChain (S : SSet.{0}) (n : ℕ) :
    RealCochain S n →ₗ[ℝ] IntChain S n →ₗ[ℤ] ℝ where
  toFun α := Finsupp.lsum ℤ fun σ =>
    { toFun := fun c : ℤ => (c : ℝ) * α σ
      map_add' := fun _ _ => by push_cast; ring
      map_smul' := fun _ _ => by simp only [smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul]; ring }
  map_add' _ _ := LinearMap.ext fun z => Finsupp.induction_linear z (by simp)
    (fun _ _ h1 h2 => by simp only [map_add, LinearMap.add_apply, h1, h2]) (fun _ _ => by simp [mul_add])
  map_smul' _ _ := LinearMap.ext fun z => Finsupp.induction_linear z (by simp)
    (fun _ _ h1 h2 => by simp only [map_add, LinearMap.smul_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2])
    (fun _ _ => by simp only [Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

@[simp] lemma realKroneckerChain_single (S : SSet.{0}) (n : ℕ) (α : RealCochain S n)
    (σ : S _⦋n⦌) (c : ℤ) : realKroneckerChain S n α (Finsupp.single σ c) = (c : ℝ) * α σ := by
  simp [realKroneckerChain]

@[simp] lemma realKroneckerChain_simplexChain (S : SSet.{0}) (n : ℕ) (α : RealCochain S n)
    (σ : S _⦋n⦌) : realKroneckerChain S n α (intSimplexChain S σ) = α σ := by
  simp [intSimplexChain]

lemma realKroneckerChain_coboundary (S : SSet.{0}) (n : ℕ) (α : RealCochain S n) (z : IntChain S (n + 1)) :
    realKroneckerChain S (n + 1) (realCoboundary S n α) z = realKroneckerChain S n α (intBoundary S n z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by
    simp only [realKroneckerChain_single, realCoboundary_apply, intBoundary_single, map_sum,
      Finset.mul_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma realKroneckerChain_chainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ)
    (α : RealCochain S₂ n) (z : IntChain S₁ n) :
    realKroneckerChain S₂ n α (intChainMap f n z) = realKroneckerChain S₁ n (realCochainMap f n α) z :=
  Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by simp [realCochainMap]

/-- Cohomology-level real Kronecker pairing `H^n(S; ℝ) →ₗ[ℝ] Hom_ℤ(H_n(S; ℤ), ℝ)`. -/
def realKronecker (S : SSet.{0}) (n : ℕ) : RealCohomology S n →ₗ[ℝ] (IntHomology S n →ₗ[ℤ] ℝ) :=
  Submodule.liftQ (realCoboundaries S n)
    { toFun := fun α => Submodule.liftQ (intBoundaries S n) ((realKroneckerChain S n α.1).comp (intCycles S n).subtype)
        (by rintro _ ⟨w, rfl⟩; change realKroneckerChain S n α.1 (intBoundary S n w) = 0
            rw [← realKroneckerChain_coboundary, show realCoboundary S n α.1 = 0 from α.2, map_zero, LinearMap.zero_apply])
      map_add' := fun _ _ => LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => by
        change realKroneckerChain S n (_ + _) _ = _; rw [map_add]; rfl
      map_smul' := fun _ _ => LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => by
        change realKroneckerChain S n (_ • _) _ = _; rw [map_smul]; rfl }
    (by cases n with
      | zero => simp [realCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; rw [LinearMap.mem_ker]; ext z; refine Submodule.Quotient.induction_on _ z fun c => ?_
                  change realKroneckerChain S (k + 1) (realCoboundary S k β) c.1 = 0
                  rw [realKroneckerChain_coboundary, show intBoundary S k c.1 = 0 from c.2, map_zero])

@[simp] lemma realKronecker_mk (S : SSet.{0}) {n : ℕ} (α : RealCochain S n)
    (hα : realCoboundary S n α = 0) (z : intCycles S n) :
    realKronecker S n (realCohomologyMk S α hα) (intHomologyMk S n z) = realKroneckerChain S n α z.1 := rfl

lemma realKronecker_map {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ)
    (x : RealCohomology S₂ n) (z : IntHomology S₁ n) :
    realKronecker S₁ n (realCohomologyMap f n x) z = realKronecker S₂ n x (intHomologyMap f n z) :=
  Quotient.inductionOn₂' x z fun α c => (realKroneckerChain_chainMap f n α.1 c.1).symm

private lemma exists_cycles_retract_real (S : SSet.{0}) (n : ℕ) :
    ∃ r : IntChain S n →ₗ[ℤ] intCycles S n, ∀ z : intCycles S n, r z.1 = z := by
  have hFree : Module.Free ℤ (IntChain S n ⧸ intCycles S n) := by
    cases n with
    | zero =>
      have : Subsingleton (IntChain S 0 ⧸ intCycles S 0) := ⟨fun a b =>
        Quotient.inductionOn₂' a b fun _ _ => by rw [← sub_eq_zero]; exact (Submodule.Quotient.mk_eq_zero _).mpr trivial⟩
      exact Module.Free.of_subsingleton ℤ _
    | succ k =>
      have := submodule_free_of_finsupp_int (LinearMap.range (intBoundary S k))
      exact Module.Free.of_equiv (LinearMap.quotKerEquivRange (intBoundary S k)).symm
  let b := Module.Free.chooseBasis ℤ (IntChain S n ⧸ intCycles S n)
  let s : (IntChain S n ⧸ intCycles S n) →ₗ[ℤ] IntChain S n :=
    (Finsupp.linearCombination ℤ fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (b i))).comp b.repr.toLinearMap
  have hs : ∀ q, (intCycles S n).mkQ (s q) = q := fun q => by
    conv_rhs => rw [← b.linearCombination_repr q]
    change (intCycles S n).mkQ (Finsupp.linearCombination ℤ _ (b.repr q)) = Finsupp.linearCombination ℤ b (b.repr q)
    rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun i _ => by rw [map_zsmul, Submodule.mkQ_apply, Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b i))]
  refine ⟨{ toFun := fun m => ⟨m - s ((intCycles S n).mkQ m), (Submodule.Quotient.mk_eq_zero _).mp (by
              change (intCycles S n).mkQ (m - s _) = 0; rw [map_sub, hs, sub_self])⟩
            map_add' := fun _ _ => Subtype.ext (by simp [map_add]; abel)
            map_smul' := fun _ _ => Subtype.ext (by simp only [RingHom.id_apply, SetLike.val_smul, map_zsmul, smul_sub]) },
    fun x => Subtype.ext (by change x.1 - s ((intCycles S n).mkQ x.1) = x.1
                             rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr x.2, map_zero, sub_zero])⟩

private lemma exists_extend_free_intLinearMap_real {Z : Type*} [AddCommGroup Z] [Module.Free ℤ Z]
    (B : Submodule ℤ Z) (φ : B →ₗ[ℤ] ℝ) :
    ∃ ψ : Z →ₗ[ℤ] ℝ, ∀ b : B, ψ b.1 = φ b := by
  classical
  let b := Module.Free.chooseBasis ℤ Z
  let e : Z →ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ Z →₀ ℚ) :=
    (Finsupp.mapRange.linearMap (Int.castAddHom ℚ).toIntLinearMap).comp b.repr.toLinearMap
  have he_inj : Function.Injective e := fun _ _ h => b.repr.injective (by
    ext i; exact Int.cast_injective (α := ℚ) (DFunLike.congr_fun h i))
  let W : Submodule ℚ (Module.Free.ChooseBasisIndex ℤ Z →₀ ℚ) := Submodule.span ℚ (Set.range fun x : B => e x.1)
  have hadd_eq : ∀ {N₁ N₂ : ℕ} {x₁ x₂ : B} {u v : Module.Free.ChooseBasisIndex ℤ Z →₀ ℚ},
      (N₁ : ℚ) • u = e x₁.1 → (N₂ : ℚ) • v = e x₂.1 →
      ((N₁ * N₂ : ℕ) : ℚ) • (u + v) = e ((N₂ : ℤ) • x₁ + (N₁ : ℤ) • x₂).1 := by
    intro N₁ N₂ x₁ x₂ u v h1 h2
    ext i; have a1 := DFunLike.congr_fun h1 i; have a2 := DFunLike.congr_fun h2 i
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, map_add, map_zsmul, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N₂ : ℚ) * a1 + (N₁ : ℚ) * a2
  have hsmul_eq : ∀ {N : ℕ} {x : B} {q : ℚ} {u : Module.Free.ChooseBasisIndex ℤ Z →₀ ℚ},
      (N : ℚ) • u = e x.1 → ((N * q.den : ℕ) : ℚ) • (q • u) = e (q.num • x).1 := by
    intro N x q u h1
    ext i; have a1 := DFunLike.congr_fun h1 i
    simp only [Finsupp.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, map_zsmul, zsmul_eq_mul, Nat.cast_mul] at a1 ⊢
    calc (N : ℚ) * (q.den : ℚ) * (q * u i) = (q * (q.den : ℚ)) * ((N : ℚ) * u i) := by ring
      _ = (q.num : ℚ) * e x.1 i := by rw [Rat.mul_den_eq_num, a1]
  have hclear : ∀ w : W, ∃ (N : ℕ) (_ : 0 < N) (x : B), (N : ℚ) • w.1 = e x.1 := fun ⟨w, hw⟩ =>
    Submodule.span_induction (by rintro _ ⟨x, rfl⟩; exact ⟨1, one_pos, x, by simp⟩) ⟨1, one_pos, 0, by simp⟩
      (by rintro _ _ _ _ ⟨N₁, h₁, x₁, hx₁⟩ ⟨N₂, h₂, x₂, hx₂⟩; exact ⟨N₁ * N₂, Nat.mul_pos h₁ h₂, _, hadd_eq hx₁ hx₂⟩)
      (by rintro q _ _ ⟨N, hN, x, hx⟩; exact ⟨N * q.den, Nat.mul_pos hN q.pos, _, hsmul_eq hx⟩) hw
  have hwd : ∀ (N₁ N₂ : ℕ) (_ : 0 < N₁) (_ : 0 < N₂) (x₁ x₂ : B) (w : Module.Free.ChooseBasisIndex ℤ Z →₀ ℚ),
      (N₁ : ℚ) • w = e x₁.1 → (N₂ : ℚ) • w = e x₂.1 → (N₁ : ℝ)⁻¹ * φ x₁ = (N₂ : ℝ)⁻¹ * φ x₂ := by
    intro N₁ N₂ h₁ h₂ x₁ x₂ w hw₁ hw₂
    have hx : (N₂ : ℤ) • x₁ = (N₁ : ℤ) • x₂ := Subtype.ext (he_inj (by
      ext i; have a1 := DFunLike.congr_fun hw₁ i; have a2 := DFunLike.congr_fun hw₂ i
      simp only [Finsupp.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, map_zsmul, zsmul_eq_mul, Int.cast_natCast] at a1 a2 ⊢
      linear_combination -(N₂ : ℚ) * a1 + (N₁ : ℚ) * a2))
    have hφ := congrArg φ hx; simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast] at hφ
    field_simp [Nat.cast_ne_zero.mpr h₁.ne', Nat.cast_ne_zero.mpr h₂.ne']; linarith
  let φW : W →ₗ[ℚ] ℝ :=
    { toFun := fun w => ((hclear w).choose : ℝ)⁻¹ * φ (hclear w).choose_spec.choose_spec.choose
      map_add' := fun w₁ w₂ => by
        obtain ⟨N₁, hN₁, x₁, hx₁⟩ := hclear w₁; obtain ⟨N₂, hN₂, x₂, hx₂⟩ := hclear w₂
        rw [hwd _ N₁ (hclear w₁).choose_spec.choose hN₁ _ x₁ w₁.1 (hclear w₁).choose_spec.choose_spec.choose_spec hx₁,
          hwd _ N₂ (hclear w₂).choose_spec.choose hN₂ _ x₂ w₂.1 (hclear w₂).choose_spec.choose_spec.choose_spec hx₂,
          hwd _ (N₁ * N₂) (hclear (w₁ + w₂)).choose_spec.choose (Nat.mul_pos hN₁ hN₂) _ _ _
            (hclear (w₁ + w₂)).choose_spec.choose_spec.choose_spec (hadd_eq hx₁ hx₂), map_add, map_zsmul, map_zsmul]
        simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr hN₁.ne', Nat.cast_ne_zero.mpr hN₂.ne']
      map_smul' := fun q w => by
        obtain ⟨N, hN, x, hx⟩ := hclear w
        rw [hwd _ N (hclear w).choose_spec.choose hN _ x w.1 (hclear w).choose_spec.choose_spec.choose_spec hx,
          hwd _ (N * q.den) (hclear (q • w)).choose_spec.choose (Nat.mul_pos hN q.pos) _ _ _
            (hclear (q • w)).choose_spec.choose_spec.choose_spec (hsmul_eq hx), map_zsmul]
        simp only [RingHom.id_apply, zsmul_eq_mul, Rat.smul_def, Nat.cast_mul, Rat.cast_def]
        field_simp [Nat.cast_ne_zero.mpr hN.ne', Nat.cast_ne_zero.mpr q.pos.ne'] }
  obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
  refine ⟨((φW.comp (W.projectionOnto W' hcomp)).restrictScalars ℤ).comp e, fun x => ?_⟩
  let wx : W := ⟨e x.1, Submodule.subset_span ⟨x, rfl⟩⟩
  change φW (W.projectionOnto W' hcomp (e x.1)) = φ x
  rw [Submodule.projectionOnto_apply_left hcomp wx]
  exact (hwd _ 1 (hclear wx).choose_spec.choose one_pos _ x wx.1 (hclear wx).choose_spec.choose_spec.choose_spec (by simp [wx])).trans (by simp)

/-- **Unconditional Real Kronecker Isomorphism:** for every simplicial set `S` and degree `n`,
`realKronecker S n : H^n(S; ℝ) →ₗ[ℝ] Hom_ℤ(H_n(S; ℤ), ℝ)` is bijective. -/
theorem realKronecker_bijective (S : SSet.{0}) (n : ℕ) :
    Function.Bijective (realKronecker S n) := by
  have heval_lin : ∀ {m : ℕ} (f : IntChain S m →ₗ[ℤ] ℝ) (z : IntChain S m),
      realKroneckerChain S m (fun σ => f (intSimplexChain S σ)) z = f z := fun f z =>
    Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ c => by
      rw [realKroneckerChain_single, show Finsupp.single σ c = c • intSimplexChain S σ by
        rw [intSimplexChain, Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, zsmul_eq_mul]
  constructor
  · exact LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Quotient.inductionOn' x (fun α hα => by
      have hvan : ∀ z : intCycles S n, realKroneckerChain S n α.1 z.1 = 0 := fun z => LinearMap.congr_fun hα (intHomologyMk S n z)
      cases n with
      | zero =>
        refine (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => ?_))
        have := hvan ⟨intSimplexChain S σ, trivial⟩; rwa [realKroneckerChain_simplexChain] at this
      | succ k =>
        have : Module.Free ℤ (intCycles S k) := submodule_free_of_finsupp_int (intCycles S k)
        have hlift : ∀ b : intBoundaries S k, ∃ w : IntChain S (k + 1), intBoundary S k w = b.1.1 :=
          fun b => by rcases b.2 with ⟨w, hw⟩; exact ⟨w, congrArg Subtype.val hw⟩
        have huniq : ∀ w₁ w₂ : IntChain S (k + 1), intBoundary S k w₁ = intBoundary S k w₂ →
            realKroneckerChain S (k + 1) α.1 w₁ = realKroneckerChain S (k + 1) α.1 w₂ := fun w₁ w₂ h => by
          rw [← sub_eq_zero, ← map_sub]; exact hvan ⟨w₁ - w₂, by change intBoundary S k _ = 0; rw [map_sub, h, sub_self]⟩
        let φB : intBoundaries S k →ₗ[ℤ] ℝ :=
          { toFun := fun b => realKroneckerChain S (k + 1) α.1 (hlift b).choose
            map_add' := fun b₁ b₂ => (huniq _ ((hlift b₁).choose + (hlift b₂).choose) (by
              rw [(hlift (b₁ + b₂)).choose_spec, map_add, (hlift b₁).choose_spec, (hlift b₂).choose_spec]; rfl)).trans (map_add _ _ _)
            map_smul' := fun m b => (huniq _ (m • (hlift b).choose) (by
              rw [(hlift (m • b)).choose_spec, map_zsmul, (hlift b).choose_spec]; rfl)).trans (map_zsmul _ _ _) }
        obtain ⟨ψZ, hψZ⟩ := exists_extend_free_intLinearMap_real (intBoundaries S k) φB
        obtain ⟨r, hr_id⟩ := exists_cycles_retract_real S k
        let β : RealCochain S k := fun τ => (ψZ.comp r) (intSimplexChain S τ)
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext (funext fun σ => ?_)⟩
        change realCoboundary S k β σ = α.1 σ
        rw [← realKroneckerChain_simplexChain S (k + 1) (realCoboundary S k β) σ, realKroneckerChain_coboundary, heval_lin (ψZ.comp r)]
        let bσ : intBoundaries S k :=
          ⟨⟨intBoundary S k (intSimplexChain S σ), intBoundary_mem_cycles S k _⟩, ⟨intSimplexChain S σ, rfl⟩⟩
        change ψZ (r bσ.1.1) = α.1 σ
        rw [hr_id bσ.1, hψZ bσ, ← realKroneckerChain_simplexChain S (k + 1) α.1 σ]
        exact huniq (hlift bσ).choose (intSimplexChain S σ) (hlift bσ).choose_spec) hx)
  · intro φ
    obtain ⟨r, hr_id⟩ := exists_cycles_retract_real S n
    let g : IntChain S n →ₗ[ℤ] ℝ := (φ.comp (intBoundaries S n).mkQ).comp r
    let α : RealCochain S n := fun σ => g (intSimplexChain S σ)
    have hα_cyc : realCoboundary S n α = 0 := funext fun τ => by
      rw [← realKroneckerChain_simplexChain S (n + 1) (realCoboundary S n α) τ, realKroneckerChain_coboundary, heval_lin g]
      change φ (Submodule.Quotient.mk (r (intBoundary S n (intSimplexChain S τ)))) = 0
      rw [hr_id ⟨intBoundary S n (intSimplexChain S τ), intBoundary_mem_cycles S n _⟩]
      exact (congrArg φ ((Submodule.Quotient.mk_eq_zero (intBoundaries S n)).mpr ⟨intSimplexChain S τ, rfl⟩)).trans (map_zero φ)
    refine ⟨realCohomologyMk S α hα_cyc, LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun c => ?_⟩
    change realKroneckerChain S n α c.1 = φ (intHomologyMk S n c); rw [heval_lin g]; change φ (intHomologyMk S n (r c.1)) = _; rw [hr_id c]

/-- `ℝ`-linear equivalence `H^n(S; ℝ) ≃ₗ[ℝ] Hom_ℤ(H_n(S; ℤ), ℝ)`. -/
def realKroneckerEquiv (S : SSet.{0}) (n : ℕ) : RealCohomology S n ≃ₗ[ℝ] (IntHomology S n →ₗ[ℤ] ℝ) :=
  LinearEquiv.ofBijective (realKronecker S n) (realKronecker_bijective S n)

/-! ### 2. Real Singular Cup Product -/

/-- Degree casts on real cochains and cohomology. -/
def realCochainCast (S : SSet.{0}) {m n : ℕ} (h : m = n) : RealCochain S m ≃ₗ[ℝ] RealCochain S n where
  toFun α σ := α (S.map (simplexCast h).op σ); invFun α σ := α (S.map (simplexCast h.symm).op σ)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv α := funext fun σ => by
    change α ((S.map (simplexCast h.symm).op ≫ S.map (simplexCast h).op) σ) = α σ
    rw [← S.map_comp, ← op_comp, simplexCast_comp, simplexCast_refl, op_id, S.map_id]; rfl
  right_inv α := funext fun σ => by
    change α ((S.map (simplexCast h).op ≫ S.map (simplexCast h.symm).op) σ) = α σ
    rw [← S.map_comp, ← op_comp, simplexCast_comp, simplexCast_refl, op_id, S.map_id]; rfl

def realCohomologyCast (S : SSet.{0}) {m n : ℕ} (h : m = n) : RealCohomology S m ≃ₗ[ℝ] RealCohomology S n := by
  subst h; exact LinearEquiv.refl ℝ _

private lemma realCohomologyCast_mk (S : SSet.{0}) {m n : ℕ} (h : m = n)
    (α : RealCochain S m) (hα : realCoboundary S m α = 0) :
    realCohomologyCast S h (realCohomologyMk S α hα) =
      realCohomologyMk S (realCochainCast S h α) (by subst h; simpa [realCochainCast, simplexCast_refl] using hα) := by
  subst h; exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => by
    change α σ = α (S.map (simplexCast rfl).op σ); rw [simplexCast_refl, op_id, S.map_id]; rfl))

/-- Real Alexander–Whitney cochain cup product. -/
def realCochainCup (S : SSet.{0}) {p q : ℕ} :
    RealCochain S p →ₗ[ℝ] RealCochain S q →ₗ[ℝ] RealCochain S (p + q) :=
  LinearMap.mk₂ ℝ (fun α β σ => α (S.map (frontFace p q).op σ) * β (S.map (backFace p q).op σ))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _)
    (fun _ _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Exact graded Leibniz rule on real cochains: `δ(α ⌣ β) = δα ⌣ β + (-1)^p • (α ⌣ δβ)`. -/
theorem realCoboundary_realCochainCup (S : SSet.{0}) {p q : ℕ}
    (α : RealCochain S p) (β : RealCochain S q) :
    realCoboundary S (p + q) (realCochainCup S α β) =
      realCochainCast S (Nat.add_right_comm p 1 q) (realCochainCup S (realCoboundary S p α) β) +
      (-1 : ℝ) ^ p • realCochainCup S α (realCoboundary S q β) := by
  funext σ
  have hmap : ∀ {k m l : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌) (v : ⦋m⦌ ⟶ ⦋l⦌) (τ : S _⦋l⦌),
      S.map u.op (S.map v.op τ) = S.map (u ≫ v).op τ := fun _ _ _ => by rw [op_comp, Functor.map_comp]; rfl
  have hδ : ∀ {m : ℕ} (i : Fin (m + 2)) (τ : S _⦋m + 1⦌), S.δ i τ = S.map (SimplexCategory.δ i).op τ := fun _ _ => rfl
  change (∑ i : Fin (p + q + 2), (-1 : ℝ) ^ i.val * (α (S.map (frontFace p q).op (S.δ i σ)) * β (S.map (backFace p q).op (S.δ i σ)))) =
    (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val * α (S.δ i (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)))) *
      β (S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) +
    (-1 : ℝ) ^ p * (α (S.map (frontFace p (q + 1)).op σ) *
      ∑ j : Fin (q + 2), (-1 : ℝ) ^ j.val * β (S.δ j (S.map (backFace p (q + 1)).op σ)))
  simp only [Finset.sum_mul, Finset.mul_sum]
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => rhs; rw [Fin.sum_univ_succ]
  have hS1 : (∑ i : Fin (p + 1), (-1 : ℝ) ^ ((e (Fin.castAdd (q + 1) i) : Fin (p + q + 2)) : ℕ) *
      (α (S.map (frontFace p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)) * β (S.map (backFace p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)))) =
      ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i.castSucc : ℕ) *
        α (S.δ i.castSucc (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ))) *
        β (S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show e (Fin.castAdd (q + 1) i) = ⟨i.1, by omega⟩ from Fin.ext rfl, hδ, hδ, hmap, hmap, hmap, hmap, hmap,
        Category.assoc, frontFace_comp_δ_le p q i, backFace_comp_δ_le p q i, Fin.val_castSucc, mul_assoc]
  have hS2 : (∑ j : Fin (q + 1), (-1 : ℝ) ^ ((e (Fin.natAdd (p + 1) j) : Fin (p + q + 2)) : ℕ) *
      (α (S.map (frontFace p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)) * β (S.map (backFace p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)))) =
      ∑ j : Fin (q + 1), (-1 : ℝ) ^ p * (α (S.map (frontFace p (q + 1)).op σ) *
          ((-1 : ℝ) ^ (j.succ : ℕ) * β (S.δ j.succ (S.map (backFace p (q + 1)).op σ)))) :=
    Finset.sum_congr rfl fun j _ => by
      rw [show e (Fin.natAdd (p + 1) j) = ⟨p + 1 + j.1, by omega⟩ from Fin.ext rfl, hδ, hδ, hmap, hmap, hmap,
        frontFace_comp_δ_gt p q j, backFace_comp_δ_gt p q j]
      simp only [Fin.val_succ]; rw [show p + 1 + j.1 = p + (j.1 + 1) by omega, pow_add]; ring
  have hmidF : S.δ (Fin.last (p + 1)) (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) =
      S.map (frontFace p (q + 1)).op σ := by rw [hδ, hmap, hmap, Category.assoc, δ_last_comp_frontFace]
  have hmidB : S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ) =
      S.δ (0 : Fin (q + 2)) (S.map (backFace p (q + 1)).op σ) := by rw [hδ, hmap, hmap, backFace_eq_δ_zero_comp_backFace]
  rw [hS1, hS2, hmidF, hmidB, Fin.val_last, Fin.val_zero, pow_zero, one_mul, pow_succ]; ring

/-- Cohomology-level real cup product `H^p(S; ℝ) →ₗ[ℝ] H^q(S; ℝ) →ₗ[ℝ] H^{p+q}(S; ℝ)`. -/
def realCup (S : SSet.{0}) {p q : ℕ} :
    RealCohomology S p →ₗ[ℝ] RealCohomology S q →ₗ[ℝ] RealCohomology S (p + q) :=
  let onCyc : realCocycles S p →ₗ[ℝ] realCocycles S q →ₗ[ℝ] RealCohomology S (p + q) :=
    LinearMap.mk₂ ℝ (fun α β => realCohomologyMk S (realCochainCup S α.1 β.1) (by
        rw [realCoboundary_realCochainCup, show realCoboundary S p α.1 = 0 from α.2,
          show realCoboundary S q β.1 = 0 from β.2, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero]))
      (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by change realCochainCup S (_ + _) _ = _; rw [map_add]; rfl)))
      (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by change realCochainCup S (_ • _) _ = _; rw [map_smul]; rfl)))
      (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _)))
      (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ _ _)))
  let onRight : realCocycles S p →ₗ[ℝ] RealCohomology S q →ₗ[ℝ] RealCohomology S (p + q) :=
    { toFun := fun α => Submodule.liftQ (realCoboundaries S q) (onCyc α) (by
        cases q with
        | zero => simp [realCoboundaries]
        | succ q' =>
          rintro _ ⟨γ, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(-1 : ℝ) ^ p • realCochainCup S α.1 γ, Subtype.ext ?_⟩
          change realCoboundary S (p + q') ((-1 : ℝ) ^ p • realCochainCup S α.1 γ) = realCochainCup S α.1 (realCoboundary S q' γ)
          rw [map_smul, realCoboundary_realCochainCup, show realCoboundary S p α.1 = 0 from α.2,
            map_zero, LinearMap.zero_apply, map_zero, zero_add, smul_smul, ← mul_pow]; norm_num)
      map_add' := fun α₁ α₂ => LinearMap.ext fun y => Quotient.inductionOn' y fun β => by
        change onCyc (α₁ + α₂) β = onCyc α₁ β + onCyc α₂ β; rw [map_add]; rfl
      map_smul' := fun r α => LinearMap.ext fun y => Quotient.inductionOn' y fun β => by
        change onCyc (r • α) β = r • onCyc α β; rw [map_smul]; rfl }
  Submodule.liftQ (realCoboundaries S p) onRight (by
    cases p with
    | zero => simp [realCoboundaries]
    | succ p' =>
      rintro _ ⟨γ, rfl⟩; refine LinearMap.ext fun y => Quotient.inductionOn' y fun β => ?_
      apply (realCohomologyCast S (Nat.add_right_comm p' 1 q)).injective; rw [LinearMap.zero_apply, map_zero]
      change realCohomologyCast S (Nat.add_right_comm p' 1 q) (realCohomologyMk S _ _) = 0
      rw [realCohomologyCast_mk]; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨realCochainCup S γ β.1, Subtype.ext ?_⟩
      change realCoboundary S (p' + q) (realCochainCup S γ β.1) = _; dsimp only
      rw [realCoboundary_realCochainCup, show realCoboundary S q β.1 = 0 from β.2, map_zero, smul_zero, add_zero]; rfl)

@[simp] lemma realCup_mk (S : SSet.{0}) {p q : ℕ}
    (α : RealCochain S p) (hα : realCoboundary S p α = 0)
    (β : RealCochain S q) (hβ : realCoboundary S q β = 0) :
    realCup S (realCohomologyMk S α hα) (realCohomologyMk S β hβ) =
      realCohomologyMk S (realCochainCup S α β) (by
        rw [realCoboundary_realCochainCup, hα, hβ, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero]) := rfl

/-! ### 3. Base-Change Map `ℝ ⊗_ℤ H^k(M; ℤ) →ₗ[ℝ] H^k_{sing}(M; ℝ)` and Compatibilities -/

/-- Cochain cast `C^n(S; ℤ) →ₗ[ℤ] C^n(S; ℝ)` via `(c : ℤ) ↦ (c : ℝ)`. -/
def intToRealCochain (S : SSet.{0}) (n : ℕ) : IntCochain S n →ₗ[ℤ] RealCochain S n where
  toFun α σ := (α σ : ℝ)
  map_add' _ _ := funext fun _ => Int.cast_add _ _
  map_smul' _ _ := funext fun _ => by simp [zsmul_eq_mul]

lemma intToRealCochain_coboundary (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) :
    realCoboundary S n (intToRealCochain S n α) = intToRealCochain S (n + 1) (intCoboundary S n α) := by
  funext σ; simp [intToRealCochain, realCoboundary_apply, intCoboundary_apply]

/-- Canonical `ℤ`-linear map `H^n(S; ℤ) →ₗ[ℤ] H^n(S; ℝ)`. -/
def intToRealCohomology (S : SSet.{0}) (n : ℕ) : IntCohomology S n →ₗ[ℤ] RealCohomology S n :=
  Submodule.liftQ (intCoboundaries S n)
    { toFun := fun α => realCohomologyMk S (intToRealCochain S n α.1)
        (by rw [intToRealCochain_coboundary, show intCoboundary S n α.1 = 0 from α.2, map_zero])
      map_add' := fun _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ _ _)) }
    (by cases n with
      | zero => simp [intCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; change (Submodule.Quotient.mk _ : RealCohomology S (k + 1)) = 0
                  rw [Submodule.Quotient.mk_eq_zero]; exact ⟨intToRealCochain S k β, Subtype.ext (intToRealCochain_coboundary S k β)⟩)

/-- Canonical `ℝ`-linear base-change map `ℝ ⊗_ℤ H^n(S; ℤ) →ₗ[ℝ] H^n(S; ℝ)`. -/
def intTensorRealToRealCohomology (S : SSet.{0}) (n : ℕ) :
    TensorProduct ℤ ℝ (IntCohomology S n) →ₗ[ℝ] RealCohomology S n :=
  liftRealTensor
    { toFun := fun r =>
        { toFun := fun α => r • intToRealCohomology S n α,
          map_add' := fun _ _ => by rw [map_add, smul_add],
          map_smul' := fun _ _ => by rw [map_zsmul, smul_comm]; rfl },
      map_add' := fun _ _ => LinearMap.ext fun _ => add_smul _ _ _,
      map_smul' := fun _ _ => LinearMap.ext fun _ => smul_assoc _ _ _ }
    (fun _ _ _ => mul_smul _ _ _)

/-- Canonical `ℝ`-linear map `ℝ ⊗_ℤ H^k(M; ℤ) →ₗ[ℝ] H^k_{sing}(M; ℝ)`. -/
def intTensorRealToRealSingular (M : Type) [TopologicalSpace M] (k : ℕ) :
    TensorProduct ℤ ℝ (IntTopCohomology M k) →ₗ[ℝ] RealSingularCohomology M k :=
  intTensorRealToRealCohomology (topSSet M) k

@[simp] lemma intTensorRealToRealCohomology_tmul (S : SSet.{0}) (n : ℕ) (r : ℝ) (α : IntCohomology S n) :
    intTensorRealToRealCohomology S n (r ⊗ₜ[ℤ] α) = r • intToRealCohomology S n α := rfl

/-- Kronecker compatibility: `⟨intTensorRealToRealSingular (r ⊗ α), z⟩ = r * (⟨α, z⟩ : ℝ)`. -/
theorem realKronecker_intTensorRealToRealCohomology (S : SSet.{0}) (n : ℕ)
    (r : ℝ) (α : IntCohomology S n) (z : IntHomology S n) :
    realKronecker S n (intTensorRealToRealCohomology S n (r ⊗ₜ[ℤ] α)) z =
      r * (intHomologyKronecker S n α z : ℝ) := by
  rw [intTensorRealToRealCohomology_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]; congr 1
  refine Quotient.inductionOn₂' α z fun c w => ?_
  change realKroneckerChain S n (intToRealCochain S n c.1) w.1 = (intKronecker S n c.1 w.1 : ℝ)
  refine Finsupp.induction_linear w.1 (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by
    simp [intToRealCochain, mul_comm]

theorem realKronecker_intTensorRealToRealSingular (M : Type) [TopologicalSpace M] (k : ℕ)
    (r : ℝ) (α : IntTopCohomology M k) (z : IntTopHomology M k) :
    realKronecker (topSSet M) k (intTensorRealToRealSingular M k (r ⊗ₜ[ℤ] α)) z =
      r * (intHomologyKronecker (topSSet M) k α z : ℝ) :=
  realKronecker_intTensorRealToRealCohomology (topSSet M) k r α z

/-- Cup-product compatibility: integral cup product tensored with `ℝ` matches `realCup`. -/
theorem intTensorRealToRealSingular_intCup (M : Type) [TopologicalSpace M] {p q : ℕ}
    (r₁ r₂ : ℝ) (α : IntTopCohomology M p) (β : IntTopCohomology M q) :
    intTensorRealToRealSingular M (p + q) ((r₁ * r₂) ⊗ₜ[ℤ] intCup (topSSet M) α β) =
      realCup (topSSet M) (intTensorRealToRealSingular M p (r₁ ⊗ₜ[ℤ] α))
        (intTensorRealToRealSingular M q (r₂ ⊗ₜ[ℤ] β)) := by
  refine Quotient.inductionOn₂' α β fun a b => ?_
  change (r₁ * r₂) • intToRealCohomology (topSSet M) (p + q)
      (intCup (topSSet M) (intCohomologyMk _ _ a) (intCohomologyMk _ _ b)) =
    realCup (topSSet M) (r₁ • intToRealCohomology (topSSet M) p (intCohomologyMk _ _ a))
      (r₂ • intToRealCohomology (topSSet M) q (intCohomologyMk _ _ b))
  rw [intCup_mk, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm r₂ r₁]; congr 1
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => Int.cast_mul _ _))

/-- The real intersection form agrees with `realCup` paired against `[M]_ℤ`. -/
theorem realIntersectionForm_eq_realKronecker_realCup
    (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M)
    (x y : IntegralCohomology.RealCohomology M (2 * k)) :
    realIntersectionForm k M O x y =
      realKronecker (topSSet M) (2 * k + 2 * k)
        (realCup (topSSet M) (intTensorRealToRealSingular M (2 * k) x)
          (intTensorRealToRealSingular M (2 * k) y))
        (intHomologyCast (topSSet M) (by omega : 4 * k = 2 * k + 2 * k) (intManifoldFundamentalClass (4 * k) M O)) := by
  refine TensorProduct.induction_on x (by simp) (fun r₁ α => TensorProduct.induction_on y (by simp) (fun r₂ β => by
    rw [realIntersectionForm_tmul, intIntersectionPairing_apply, ← intTensorRealToRealSingular_intCup,
      realKronecker_intTensorRealToRealSingular])
    (fun _ _ h1 h2 => by simp only [map_add, LinearMap.add_apply, h1, h2]))
    (fun _ _ h1 h2 => by simp only [map_add, LinearMap.add_apply, h1, h2])

/-! ### 4. Bijectivity for Compact Manifolds and de Rham Bridge -/

private lemma quotTorsion_isTorsionFree (A : Type*) [AddCommGroup A] :
    Module.IsTorsionFree ℤ (A ⧸ Submodule.torsion ℤ A) := by
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun m q hmq => ?_
  by_cases hm : m = 0
  · exact Or.inl hm
  · refine Or.inr (Quotient.inductionOn' q (fun a hma => ?_) hmq)
    rcases (Submodule.Quotient.mk_eq_zero _).mp hma with ⟨⟨b, hb⟩, hba⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨b * m, mem_nonZeroDivisors_iff_ne_zero.mpr
      (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb) hm)⟩, ?_⟩
    change (b * m) • a = 0; rw [mul_smul]; exact hba

private def homToTorsionFreeEquivFun {H R : Type*} [AddCommGroup H] [CommRing R] [Module.IsTorsionFree ℤ R]
    {r : ℕ} (b : Module.Basis (Fin r) ℤ (H ⧸ Submodule.torsion ℤ H)) :
    (H →ₗ[ℤ] R) ≃ₗ[R] (Fin r → R) := by
  let T := Submodule.torsion ℤ H
  let lift (i : Fin r) : H := Classical.choose (Submodule.Quotient.mk_surjective T (b i))
  have hlift : ∀ i, T.mkQ (lift i) = b i := fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective T (b i))
  refine LinearEquiv.ofLinearMap
    { toFun := fun φ i => φ (lift i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    { toFun := fun v =>
        { toFun := fun z => ∑ i : Fin r, (b.repr (T.mkQ z) i) • v i,
          map_add' := fun _ _ => by simp only [map_add, Finsupp.add_apply, add_zsmul, Finset.sum_add_distrib],
          map_smul' := fun _ _ => by simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum]; rfl },
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [Finset.sum_add_distrib],
      map_smul' := fun c v => LinearMap.ext fun z => by
        change ∑ i : Fin r, (b.repr (T.mkQ z) i) • (c * v i) = c * ∑ i : Fin r, (b.repr (T.mkQ z) i) • v i
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [zsmul_eq_mul]; ring }
    (LinearMap.ext fun v => funext fun i => by
      change ∑ j : Fin r, (b.repr (T.mkQ (lift i)) j) • v j = v i; rw [hlift i, b.repr_self]; simp [Finsupp.single_apply])
    (LinearMap.ext fun φ => LinearMap.ext fun z => by
      have hkill : ∀ w ∈ T, φ w = 0 := fun w ⟨⟨m, hm⟩, hmw⟩ =>
        (Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance m (φ w) (by rw [← map_zsmul, show m • w = 0 from hmw, map_zero])).resolve_left
          (mem_nonZeroDivisors_iff_ne_zero.mp hm)
      let z' : H := ∑ i : Fin r, (b.repr (T.mkQ z) i) • lift i
      have hdiff : z - z' ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (by
        change T.mkQ (z - z') = 0; rw [map_sub, map_sum]
        have hz' : ∑ i : Fin r, T.mkQ ((b.repr (T.mkQ z) i) • lift i) = T.mkQ z := by
          conv_rhs => rw [← b.sum_repr (T.mkQ z)]
          exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hlift i]
        rw [hz', sub_self])
      change ∑ i : Fin r, (b.repr (T.mkQ z) i) • φ (lift i) = φ z
      rw [show φ z = φ z' from sub_eq_zero.mp (by rw [← map_sub]; exact hkill _ hdiff), map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_zsmul φ _ _).symm)

/-- **Universal Coefficient Base-Change Isomorphism:** whenever `H_k(S; ℤ)` and `H_{k-1}(S; ℤ)`
are finitely generated over `ℤ`, `ℝ ⊗_ℤ H^k(S; ℤ) →ₗ[ℝ] H^k(S; ℝ)` is bijective. -/
theorem intTensorRealToRealCohomology_bijective (S : SSet.{0}) (k : ℕ)
    (hfin_k : Module.Finite ℤ (IntHomology S k))
    (hfin_prev : k = 0 ∨ Module.Finite ℤ (IntHomology S (k - 1))) :
    Function.Bijective (intTensorRealToRealCohomology S k) := by
  have hcomp_bij : Function.Bijective ((realKronecker S k).comp (intTensorRealToRealCohomology S k)) := by
    let T_H := Submodule.torsion ℤ (IntHomology S k); let T_C := Submodule.torsion ℤ (IntCohomology S k)
    have : Module.Finite ℤ (IntHomology S k ⧸ T_H) := Module.Finite.of_surjective T_H.mkQ (Submodule.Quotient.mk_surjective T_H)
    have : Module.IsTorsionFree ℤ (IntHomology S k ⧸ T_H) := quotTorsion_isTorsionFree _
    obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := IntHomology S k ⧸ T_H)
    let eC : (IntCohomology S k ⧸ T_C) ≃ₗ[ℤ] (IntHomology S k →ₗ[ℤ] ℤ) :=
      (Submodule.quotEquivOfEq _ _ (intHomologyKronecker_ker_eq_torsion S k hfin_prev).symm).trans
        (LinearEquiv.ofBijective (Submodule.liftQ _ (intHomologyKronecker S k) le_rfl)
          ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
            fun φ => by obtain ⟨α, rfl⟩ := intHomologyKronecker_surjective S k φ; exact ⟨Submodule.Quotient.mk α, rfl⟩⟩)
    let eFreeFin : (IntCohomology S k ⧸ T_C) ≃ₗ[ℤ] (Fin r → ℤ) := eC.trans (homToTorsionFreeEquivFun b)
    let eHomR : (IntHomology S k →ₗ[ℤ] ℝ) ≃ₗ[ℝ] (Fin r → ℝ) := homToTorsionFreeEquivFun b
    let liftC (i : Fin r) : IntCohomology S k :=
      Classical.choose (Submodule.Quotient.mk_surjective T_C (eFreeFin.symm (Pi.single (M := fun _ => ℤ) i 1)))
    have hliftC : ∀ i, T_C.mkQ (liftC i) = eFreeFin.symm (Pi.single (M := fun _ => ℤ) i 1) :=
      fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective T_C (eFreeFin.symm (Pi.single (M := fun _ => ℤ) i 1)))
    let eTens : TensorProduct ℤ ℝ (IntCohomology S k) ≃ₗ[ℝ] (Fin r → ℝ) := by
      let fwd : TensorProduct ℤ ℝ (IntCohomology S k) →ₗ[ℝ] (Fin r → ℝ) := liftRealTensor
        { toFun := fun c =>
            { toFun := fun α i => c * (eFreeFin (T_C.mkQ α) i : ℝ),
              map_add' := fun _ _ => funext fun _ => by simp [map_add, mul_add],
              map_smul' := fun _ _ => funext fun _ => by simp [zsmul_eq_mul]; ring },
          map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [add_mul],
          map_smul' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [zsmul_eq_mul]; ring }
        (fun _ _ _ => funext fun _ => by simp [mul_assoc])
      let bwd : (Fin r → ℝ) →ₗ[ℝ] TensorProduct ℤ ℝ (IntCohomology S k) :=
        { toFun := fun v => ∑ i : Fin r, v i ⊗ₜ[ℤ] liftC i
          map_add' := fun _ _ => by simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
          map_smul' := fun c v => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => rfl }
      refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun v => funext fun j => ?_)
        (LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun c α => ?_)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2]))
      · change fwd (∑ i : Fin r, v i ⊗ₜ[ℤ] liftC i) j = v j; rw [map_sum, Finset.sum_apply]
        have hterm : ∀ i : Fin r, fwd (v i ⊗ₜ[ℤ] liftC i) j = v i * ((Pi.single (M := fun _ => ℤ) i 1 j : ℤ) : ℝ) := fun i => by
          change v i * (eFreeFin (T_C.mkQ (liftC i)) j : ℝ) = _; rw [hliftC i, eFreeFin.apply_symm_apply]
        simp [hterm, Pi.single_apply]
      · change (∑ i : Fin r, (c * (eFreeFin (T_C.mkQ α) i : ℝ)) ⊗ₜ[ℤ] liftC i) = c ⊗ₜ[ℤ] α
        let α' : IntCohomology S k := ∑ i : Fin r, (eFreeFin (T_C.mkQ α) i) • liftC i
        have hdiff : α - α' ∈ T_C := (Submodule.Quotient.mk_eq_zero T_C).mp (by
          apply eFreeFin.injective; rw [map_zero]; funext j
          change eFreeFin (T_C.mkQ (α - α')) j = 0; rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero]
          simp [α', map_sum, map_zsmul, hliftC, eFreeFin.apply_symm_apply, Pi.single_apply])
        have hkill : c ⊗ₜ[ℤ] (α - α') = 0 := by
          rcases hdiff with ⟨⟨m, hm⟩, hma⟩
          have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hm)
          calc c ⊗ₜ[ℤ] (α - α') = (m • (c / (m : ℝ))) ⊗ₜ[ℤ] (α - α') := by congr 1; rw [zsmul_eq_mul, mul_div_cancel₀ c hmR]
            _ = (c / (m : ℝ)) ⊗ₜ[ℤ] (m • (α - α')) := tmul_zsmul_eq m _ _
            _ = 0 := by rw [show m • (α - α') = 0 from hma, TensorProduct.tmul_zero]
        rw [show c ⊗ₜ[ℤ] α = c ⊗ₜ[ℤ] α' from sub_eq_zero.mp (by rw [← TensorProduct.tmul_sub]; exact hkill), TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show c * (eFreeFin (T_C.mkQ α) i : ℝ) = (eFreeFin (T_C.mkQ α) i) • c by rw [zsmul_eq_mul, mul_comm]]
        exact tmul_zsmul_eq _ _ _
    have hcomm : (realKronecker S k).comp (intTensorRealToRealCohomology S k) =
        eHomR.symm.toLinearMap.comp eTens.toLinearMap := by
      refine LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun c α => ?_)
        (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      apply eHomR.injective
      change eHomR (realKronecker S k (intTensorRealToRealCohomology S k (c ⊗ₜ[ℤ] α))) = eHomR (eHomR.symm (eTens (c ⊗ₜ[ℤ] α)))
      rw [eHomR.apply_symm_apply]; funext i; exact realKronecker_intTensorRealToRealCohomology S k c α _
    rw [hcomm]; exact eHomR.symm.bijective.comp eTens.bijective
  exact ⟨fun x y h => hcomp_bij.1 (by simp [h]),
    fun y => by obtain ⟨x, hx⟩ := hcomp_bij.2 (realKronecker S k y); exact ⟨x, (realKronecker_bijective S k).1 hx⟩⟩

/-- **Real Singular Cohomology Base-Change Isomorphism for Compact Manifolds:** for every compact
Hausdorff topological `d`-manifold `M`, `ℝ ⊗_ℤ H^k(M; ℤ) →ₗ[ℝ] H^k_{sing}(M; ℝ)` is bijective. -/
theorem intTensorRealToRealSingular_bijective (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (k : ℕ) :
    Function.Bijective (intTensorRealToRealSingular M k) :=
  intTensorRealToRealCohomology_bijective (topSSet M) k (intManifold_homology_finite d M k)
    (if hk : k = 0 then Or.inl hk else Or.inr (intManifold_homology_finite d M (k - 1)))

/-- `ℝ`-linear equivalence `ℝ ⊗_ℤ H^k(M; ℤ) ≃ₗ[ℝ] H^k_{sing}(M; ℝ)` on compact topological manifolds. -/
def intTensorRealEquivRealSingular (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (k : ℕ) :
    TensorProduct ℤ ℝ (IntTopCohomology M k) ≃ₗ[ℝ] RealSingularCohomology M k :=
  LinearEquiv.ofBijective (intTensorRealToRealSingular M k) (intTensorRealToRealSingular_bijective d M k)

/-- **Canonical de Rham–to–Base-Changed-Integral-Cohomology Isomorphism:**
`H^k_{dR}(M) ≃ₗ[ℝ] ℝ ⊗_ℤ H^k(M; ℤ)` for every compact Hausdorff smooth boundaryless `d`-manifold. -/
def deRhamEquivIntTensorReal (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [BoundarylessManifold (𝓡 d) M] (k : ℕ) :
    DeRhamCohomology (𝓡 d) M k ≃ₗ[ℝ] TensorProduct ℤ ℝ (IntTopCohomology M k) :=
  (deRhamEquiv d M k).trans (intTensorRealEquivRealSingular d M k).symm

/-! ### 5. Concrete Non-Vacuous Sanity Checks (`PUnit` and `S¹`) -/

/-- Witness on `PUnit`: `1 ⊗ 1` pairs to `+1` against `punitZeroCycle`. -/
theorem intTensorRealToRealSingular_punit_sanity :
    realKronecker (topSSet PUnit.{1}) 0
      (intTensorRealToRealSingular PUnit.{1} 0 ((1 : ℝ) ⊗ₜ[ℤ] intCohomologyOne (topSSet PUnit.{1}))) punitZeroCycle = 1 := by
  rw [realKronecker_intTensorRealToRealSingular, one_mul]
  change ((intKronecker (topSSet PUnit.{1}) 0 (intCochainOne _) (intSimplexChain _ _) : ℤ) : ℝ) = 1
  rw [intKronecker_simplexChain]; simp [intCochainOne]

/-- Witness on `S¹`: `[dθ] ∈ H¹_{dR}(S¹)` maps to a nonzero class in `ℝ ⊗_ℤ H¹(S¹; ℤ)`. -/
theorem deRhamEquivIntTensorReal_angleFormSphere_ne_zero :
    deRhamEquivIntTensorReal 1 (SmoothSphere 1) 1 (deRhamMk (𝓡 1) (SmoothSphere 1) angleFormSphere extDeriv_angleFormSphere) ≠ 0 :=
  (map_ne_zero_iff _ (deRhamEquivIntTensorReal 1 (SmoothSphere 1) 1).injective).mpr deRhamMk_angleFormSphere_ne_zero

end SymmetryPhysics.Topology.GeometricBordism
