/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.CP2OrientedEmbedding
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.RealCohomologyUCTBridge
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup

/-!
# Oriented Bordism Invariance of the Topological Signature

Proves Thom's oriented bordism invariance of `manifoldSignature` and constructs the signature
bordism homomorphism on `ThetaBordismGroup (4 * k) m N`:

1. **Lagrangian signature vanishing (`bilinSignature_eq_zero_of_lagrangian`):** any nondegenerate
   symmetric real bilinear form admitting an isotropic subspace `L` with `dim V ≤ 2 * dim L` has
   signature `0`.
2. **Exactness of `ℝ ⊗_ℤ -` (`mapRealTensorMod_exact`)** and chain-level coboundary–cap–boundary
   adjointness (`realKronecker_intRelCapRel_intCoboundaryConnect`).
3. **Oriented boundary vanishing (`manifoldSignature_eq_zero_of_orientedBoundary`):** if `(W, ∂W)`
   is a compact Hausdorff collared smooth `(4k+1)`-manifold with boundary and interior orientation
   `O_int`, then `manifoldSignature k ↥∂W (intCollaredBoundaryOrientation C O_int) = 0`.
4. **Signature bordism homomorphism (`signatureBordismHom`)** and concrete `ℂℙ²` witnesses
   (`signatureBordismHom_cp2 = 1`, `cp2_refl_bordism_boundary_witness`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology Manifold IsManifold Set Function
open scoped BigOperators TensorProduct Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality Mod2CapProduct LocalEuclideanHomology IntegralCohomology
  Tubular PontryaginThom Tangential Theta ComplexProj

/-! ### 1. Lagrangian Signature Vanishing -/

/-- **Lagrangian Signature Vanishing:** if `(V, B)` is a finite-dimensional nondegenerate symmetric
real bilinear form admitting an isotropic subspace `L` with `dim V ≤ 2 * dim L`, then its
signature vanishes. -/
theorem bilinSignature_eq_zero_of_lagrangian {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ u v, B u v = B v u) (hnondeg : ∀ u, (∀ v, B u v = 0) → u = 0)
    (L : Submodule ℝ V) (hiso : ∀ u ∈ L, ∀ v ∈ L, B u v = 0)
    (hdim : Module.finrank ℝ V ≤ 2 * Module.finrank ℝ L) :
    bilinSignature B hsymm hnondeg = 0 := by
  obtain ⟨P, N, hPN⟩ := exists_isPosNegSplitting B hsymm hnondeg
  have hLP : L ⊓ P = ⊥ := eq_bot_iff.mpr fun x ⟨hxL, hxP⟩ => by
    by_contra hx0; linarith [hiso x hxL x hxL, hPN.2.1 x hxP hx0]
  have hLN : L ⊓ N = ⊥ := eq_bot_iff.mpr fun x ⟨hxL, hxN⟩ => by
    by_contra hx0; linarith [hiso x hxL x hxL, hPN.2.2 x hxN hx0]
  have h1 : Module.finrank ℝ L + Module.finrank ℝ P ≤ Module.finrank ℝ V := by
    have := Submodule.finrank_sup_add_finrank_inf_eq L P
    rw [hLP, finrank_bot, add_zero] at this
    exact this ▸ Submodule.finrank_le (L ⊔ P)
  have h2 : Module.finrank ℝ L + Module.finrank ℝ N ≤ Module.finrank ℝ V := by
    have := Submodule.finrank_sup_add_finrank_inf_eq L N
    rw [hLN, finrank_bot, add_zero] at this
    exact this ▸ Submodule.finrank_le (L ⊔ N)
  have hsum : Module.finrank ℝ P + Module.finrank ℝ N = Module.finrank ℝ V := by
    have := Submodule.finrank_sup_add_finrank_inf_eq P N
    rw [hPN.1.sup_eq_top, hPN.1.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
    exact this.symm
  rw [bilinSignature_eq_of_splitting hsymm hnondeg hPN]
  have heq : Module.finrank ℝ P = Module.finrank ℝ N := by omega
  rw [heq, sub_self]

/-! ### 2. Exactness of `ℝ ⊗_ℤ -` -/

private def liftRealTensorMod {A W : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup W] [Module ℝ W] (f : ℝ →ₗ[ℤ] A →ₗ[ℤ] W)
    (hsmul : ∀ (c r : ℝ) (a : A), f (c * r) a = c • f r a) :
    TensorProduct ℤ ℝ A →ₗ[ℝ] W where
  toFun := TensorProduct.lift f
  map_add' := map_add _
  map_smul' c x := TensorProduct.induction_on x (by simp)
    (fun r a => by
      change TensorProduct.lift f ((c * r) ⊗ₜ[ℤ] a) = c • TensorProduct.lift f (r ⊗ₜ[ℤ] a)
      simp only [TensorProduct.lift.tmul]; exact hsmul c r a)
    (fun _ _ hu hv => by simp [smul_add, map_add, hu, hv])

/-- Functorial `ℝ`-linear map `ℝ ⊗[ℤ] A →ₗ[ℝ] ℝ ⊗[ℤ] B` respecting arbitrary `[Module ℤ]` instances. -/
def mapRealTensorMod {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (g : A →ₗ[ℤ] B) : TensorProduct ℤ ℝ A →ₗ[ℝ] TensorProduct ℤ ℝ B :=
  liftRealTensorMod
    { toFun := fun r => (TensorProduct.mk ℤ ℝ B r).comp g
      map_add' := fun r₁ r₂ => LinearMap.ext fun a => TensorProduct.add_tmul r₁ r₂ (g a)
      map_smul' := fun m r => LinearMap.ext fun a => TensorProduct.smul_tmul' m r (g a) }
    (fun _ _ _ => rfl)

/-- `ℝ`-linear functional `ℝ ⊗_ℤ A →ₗ[ℝ] ℝ` induced by `φ : A →ₗ[ℤ] ℝ`. -/
def evalRealTensor {A : Type*} [AddCommGroup A] [Module ℤ A] (φ : A →ₗ[ℤ] ℝ) :
    TensorProduct ℤ ℝ A →ₗ[ℝ] ℝ :=
  liftRealTensorMod
    { toFun := fun r =>
        { toFun := fun a => r * φ a
          map_add' := fun a b => by rw [map_add, mul_add]
          map_smul' := fun m a => by simp only [RingHom.id_apply, map_smul, zsmul_eq_mul]; ring }
      map_add' := fun r₁ r₂ => LinearMap.ext fun a => add_mul r₁ r₂ (φ a)
      map_smul' := fun m r => LinearMap.ext fun a => by
        change (m • r) * φ a = m • (r * φ a); simp only [zsmul_eq_mul]; ring }
    (fun c r a => by change (c * r) * φ a = c * (r * φ a); ring)

@[simp] lemma evalRealTensor_tmul {A : Type*} [AddCommGroup A] [Module ℤ A]
    (φ : A →ₗ[ℤ] ℝ) (r : ℝ) (a : A) : evalRealTensor φ (r ⊗ₜ[ℤ] a) = r * φ a := rfl

lemma evalRealTensor_comp_mapRealTensorMod {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] (g : A →ₗ[ℤ] B) (φ : B →ₗ[ℤ] ℝ) (x : TensorProduct ℤ ℝ A) :
    evalRealTensor φ (mapRealTensorMod g x) = evalRealTensor (φ.comp g) x :=
  TensorProduct.induction_on x (by simp) (fun _ _ => rfl) (fun _ _ h1 h2 => by simp [map_add, h1, h2])

lemma eq_zero_of_evalRealTensor_eq_zero {A : Type*} [AddCommGroup A] [mA : Module ℤ A]
    {x : TensorProduct ℤ ℝ A} (h : ∀ φ : A →ₗ[ℤ] ℝ, evalRealTensor φ x = 0) : x = 0 := by
  obtain rfl : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  by_contra hx
  let S : Submodule ℝ (TensorProduct ℤ ℝ A) := Submodule.span ℝ {x}
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let ψS : S →ₗ[ℝ] ℝ :=
    { toFun := fun s => (Submodule.mem_span_singleton.mp s.2).choose
      map_add' := fun s₁ s₂ => sub_eq_zero.mp <| (smul_eq_zero.mp (by
        rw [sub_smul, add_smul, (Submodule.mem_span_singleton.mp s₁.2).choose_spec,
          (Submodule.mem_span_singleton.mp s₂.2).choose_spec,
          (Submodule.mem_span_singleton.mp (s₁ + s₂).2).choose_spec]; exact sub_self _)).resolve_right hx
      map_smul' := fun c s => sub_eq_zero.mp <| (smul_eq_zero.mp (by
        rw [RingHom.id_apply, smul_eq_mul, sub_smul, mul_smul, (Submodule.mem_span_singleton.mp s.2).choose_spec,
          (Submodule.mem_span_singleton.mp (c • s).2).choose_spec]; exact sub_self _)).resolve_right hx }
  let ψ : TensorProduct ℤ ℝ A →ₗ[ℝ] ℝ := ψS.comp (S.projectionOnto T hST)
  let φ : A →ₗ[ℤ] ℝ :=
    { toFun := fun a => ψ (1 ⊗ₜ[ℤ] a)
      map_add' := fun a b => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun m a => by
        have htmul : ((1 : ℝ) ⊗ₜ[ℤ] (m • a) : TensorProduct ℤ ℝ A) = (m : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] a) := by
          calc ((1 : ℝ) ⊗ₜ[ℤ] (m • a) : TensorProduct ℤ ℝ A)
              = m • ((1 : ℝ) ⊗ₜ[ℤ] a) := (TensorProduct.mk ℤ ℝ A (1 : ℝ)).map_smul m a
            _ = (m • (1 : ℝ)) ⊗ₜ[ℤ] a := TensorProduct.smul_tmul' m (1 : ℝ) a
            _ = ((m : ℝ) * 1) ⊗ₜ[ℤ] a := by rw [zsmul_eq_mul]
            _ = (m : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] a) := (TensorProduct.smul_tmul' (m : ℝ) (1 : ℝ) a).symm
        change ψ ((1 : ℝ) ⊗ₜ[ℤ] (m • a)) = m • ψ ((1 : ℝ) ⊗ₜ[ℤ] a)
        rw [htmul, map_smul, smul_eq_mul, zsmul_eq_mul] }
  have hψ_eq : evalRealTensor φ = ψ := LinearMap.ext fun y => TensorProduct.induction_on y (by simp)
    (fun r a => by
      change r * ψ (1 ⊗ₜ[ℤ] a) = ψ (r ⊗ₜ[ℤ] a)
      rw [← smul_eq_mul, ← map_smul]; congr 1
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])
    (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  have hxS : x ∈ S := Submodule.subset_span (Set.mem_singleton x)
  have hψx : ψ x = 1 := by
    change ψS (S.projectionOnto T hST x) = 1
    rw [Submodule.projectionOnto_apply_left hST ⟨x, hxS⟩]
    have hspec := (Submodule.mem_span_singleton.mp hxS).choose_spec
    exact sub_eq_zero.mp <| (smul_eq_zero.mp (by
      change ((Submodule.mem_span_singleton.mp hxS).choose - 1) • x = 0
      rw [sub_smul, one_smul, hspec, sub_self])).resolve_right hx
  have := h φ; rw [hψ_eq, hψx] at this; exact one_ne_zero this

/-- Divisibility of `ℝ`: every `ℤ`-linear map from a submodule `K ≤ C` into `ℝ` extends to `C`. -/
lemma exists_extend_intLinearMap_real {C : Type*} [AddCommGroup C] [mC : Module ℤ C]
    (K : Submodule ℤ C) (φ : K →ₗ[ℤ] ℝ) : ∃ ψ : C →ₗ[ℤ] ℝ, ∀ k : K, ψ k.1 = φ k := by
  obtain rfl : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  let F := C →₀ ℤ
  let π : F →ₗ[ℤ] C := Finsupp.linearCombination ℤ (id : C → C)
  have hπ_single : ∀ c : C, π (Finsupp.single c (1 : ℤ)) = c := fun c => by
    change Finsupp.linearCombination ℤ (id : C → C) (Finsupp.single c (1 : ℤ)) = c
    rw [Finsupp.linearCombination_single, one_zsmul]; rfl
  let K' : Submodule ℤ F := K.comap π
  let φ' : K' →ₗ[ℤ] ℝ :=
    { toFun := fun x => φ ⟨π x.1, x.2⟩
      map_add' := fun x y => by
        change φ ⟨π (x.1 + y.1), _⟩ = φ ⟨π x.1, x.2⟩ + φ ⟨π y.1, y.2⟩
        rw [← map_add]; exact congrArg φ (Subtype.ext (map_add π x.1 y.1))
      map_smul' := fun m x => by
        change φ ⟨π (m • x.1), _⟩ = m • φ ⟨π x.1, x.2⟩
        rw [← map_zsmul]; exact congrArg φ (Subtype.ext (map_zsmul π m x.1)) }
  let e : F →ₗ[ℤ] (C →₀ ℚ) := Finsupp.mapRange.linearMap (Int.castAddHom ℚ).toIntLinearMap
  have he_inj : Injective e := fun _ _ h => Finsupp.ext fun c => Int.cast_injective (α := ℚ) (DFunLike.congr_fun h c)
  let W : Submodule ℚ (C →₀ ℚ) := Submodule.span ℚ (Set.range fun x : K' => e x.1)
  have hadd_eq : ∀ {N₁ N₂ : ℕ} {x₁ x₂ : K'} {u v : C →₀ ℚ},
      (N₁ : ℚ) • u = e x₁.1 → (N₂ : ℚ) • v = e x₂.1 →
      ((N₁ * N₂ : ℕ) : ℚ) • (u + v) = e ((N₂ : ℤ) • x₁ + (N₁ : ℤ) • x₂).1 := by
    intro N₁ N₂ x₁ x₂ u v h1 h2; ext i; have a1 := DFunLike.congr_fun h1 i; have a2 := DFunLike.congr_fun h2 i
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, map_add, map_zsmul, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N₂ : ℚ) * a1 + (N₁ : ℚ) * a2
  have hsmul_eq : ∀ {N : ℕ} {x : K'} {q : ℚ} {u : C →₀ ℚ},
      (N : ℚ) • u = e x.1 → ((N * q.den : ℕ) : ℚ) • (q • u) = e (q.num • x).1 := by
    intro N x q u h1; ext i; have a1 := DFunLike.congr_fun h1 i
    simp only [Finsupp.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, map_zsmul, zsmul_eq_mul, Nat.cast_mul] at a1 ⊢
    calc (N : ℚ) * (q.den : ℚ) * (q * u i) = (q * (q.den : ℚ)) * ((N : ℚ) * u i) := by ring
      _ = (q.num : ℚ) * e x.1 i := by rw [Rat.mul_den_eq_num, a1]
  have hclear : ∀ w : W, ∃ (N : ℕ) (_ : 0 < N) (x : K'), (N : ℚ) • w.1 = e x.1 := fun ⟨w, hw⟩ =>
    Submodule.span_induction (by rintro _ ⟨x, rfl⟩; exact ⟨1, one_pos, x, by simp⟩) ⟨1, one_pos, 0, by simp⟩
      (by rintro _ _ _ _ ⟨N₁, h₁, x₁, hx₁⟩ ⟨N₂, h₂, x₂, hx₂⟩; exact ⟨N₁ * N₂, Nat.mul_pos h₁ h₂, _, hadd_eq hx₁ hx₂⟩)
      (by rintro q _ _ ⟨N, hN, x, hx⟩; exact ⟨N * q.den, Nat.mul_pos hN q.pos, _, hsmul_eq hx⟩) hw
  have hwd : ∀ (N₁ N₂ : ℕ) (_ : 0 < N₁) (_ : 0 < N₂) (x₁ x₂ : K') (w : C →₀ ℚ),
      (N₁ : ℚ) • w = e x₁.1 → (N₂ : ℚ) • w = e x₂.1 → (N₁ : ℝ)⁻¹ * φ' x₁ = (N₂ : ℝ)⁻¹ * φ' x₂ := by
    intro N₁ N₂ h₁ h₂ x₁ x₂ w hw₁ hw₂
    have hx : (N₂ : ℤ) • x₁ = (N₁ : ℤ) • x₂ := Subtype.ext (he_inj (by
      ext i; have a1 := DFunLike.congr_fun hw₁ i; have a2 := DFunLike.congr_fun hw₂ i
      simp only [Finsupp.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, map_zsmul, zsmul_eq_mul, Int.cast_natCast] at a1 a2 ⊢
      linear_combination -(N₂ : ℚ) * a1 + (N₁ : ℚ) * a2))
    have hφ := congrArg φ' hx; simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast] at hφ
    field_simp [Nat.cast_ne_zero.mpr h₁.ne', Nat.cast_ne_zero.mpr h₂.ne']; linarith
  let φW : W →ₗ[ℚ] ℝ :=
    { toFun := fun w => ((hclear w).choose : ℝ)⁻¹ * φ' (hclear w).choose_spec.choose_spec.choose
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
  let ψ' : F →ₗ[ℤ] ℝ := ((φW.comp (W.projectionOnto W' hcomp)).restrictScalars ℤ).comp e
  have hψ'_ext : ∀ x : K', ψ' x.1 = φ' x := fun x => by
    let wx : W := ⟨e x.1, Submodule.subset_span ⟨x, rfl⟩⟩
    change φW (W.projectionOnto W' hcomp (e x.1)) = φ' x
    rw [Submodule.projectionOnto_apply_left hcomp wx]
    exact (hwd _ 1 (hclear wx).choose_spec.choose one_pos _ x wx.1 (hclear wx).choose_spec.choose_spec.choose_spec (by simp [wx])).trans (by simp)
  have hψ'_ker : ∀ u : F, π u = 0 → ψ' u = 0 := fun u hu => by
    have huK : u ∈ K' := by show π u ∈ K; rw [hu]; exact K.zero_mem
    rw [hψ'_ext ⟨u, huK⟩]; change φ ⟨π u, huK⟩ = 0; rw [show (⟨π u, huK⟩ : K) = 0 from Subtype.ext hu, map_zero]
  refine ⟨{ toFun := fun c => ψ' (Finsupp.single c 1)
            map_add' := fun c₁ c₂ => sub_eq_zero.mp <| by
              rw [← map_add, ← map_sub]; exact hψ'_ker _ (by rw [map_sub, map_add, hπ_single, hπ_single, hπ_single, sub_self])
            map_smul' := fun m c => sub_eq_zero.mp <| by
              rw [RingHom.id_apply, ← map_zsmul, ← map_sub]
              exact hψ'_ker _ (by rw [map_sub, map_zsmul, hπ_single, hπ_single, sub_self]) }, fun k => ?_⟩
  have hk' : Finsupp.single k.1 (1 : ℤ) ∈ K' := by show π (Finsupp.single k.1 1) ∈ K; rw [hπ_single]; exact k.2
  exact (hψ'_ext ⟨Finsupp.single k.1 1, hk'⟩).trans (congrArg φ (Subtype.ext (hπ_single k.1)))

/-- Flatness of `ℝ` over `ℤ`: tensoring an exact sequence `A → B → C` with `ℝ` stays exact. -/
theorem mapRealTensorMod_exact {A B C : Type*} [AddCommGroup A] [mA : Module ℤ A]
    [AddCommGroup B] [mB : Module ℤ B] [AddCommGroup C] [mC : Module ℤ C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hex : LinearMap.ker g = LinearMap.range f) :
    LinearMap.ker (mapRealTensorMod g) = LinearMap.range (mapRealTensorMod f) := by
  obtain rfl : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  obtain rfl : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  refine le_antisymm (fun x hx => ?_) ?_
  · let R := LinearMap.range (mapRealTensorMod f)
    by_contra hxR
    have hq0 : R.mkQ x ≠ 0 := fun h => hxR ((Submodule.Quotient.mk_eq_zero R).mp h)
    let S : Submodule ℝ (TensorProduct ℤ ℝ B ⧸ R) := Submodule.span ℝ {R.mkQ x}
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    let ψS : S →ₗ[ℝ] ℝ :=
      { toFun := fun s => (Submodule.mem_span_singleton.mp s.2).choose
        map_add' := fun s₁ s₂ => sub_eq_zero.mp <| (smul_eq_zero.mp (by
          rw [sub_smul, add_smul, (Submodule.mem_span_singleton.mp s₁.2).choose_spec,
            (Submodule.mem_span_singleton.mp s₂.2).choose_spec,
            (Submodule.mem_span_singleton.mp (s₁ + s₂).2).choose_spec]; exact sub_self _)).resolve_right hq0
        map_smul' := fun c s => sub_eq_zero.mp <| (smul_eq_zero.mp (by
          rw [RingHom.id_apply, smul_eq_mul, sub_smul, mul_smul, (Submodule.mem_span_singleton.mp s.2).choose_spec,
            (Submodule.mem_span_singleton.mp (c • s).2).choose_spec]; exact sub_self _)).resolve_right hq0 }
    let ψ : (TensorProduct ℤ ℝ B ⧸ R) →ₗ[ℝ] ℝ := ψS.comp (S.projectionOnto T hST)
    let φB : B →ₗ[ℤ] ℝ :=
      { toFun := fun b => ψ (R.mkQ (1 ⊗ₜ[ℤ] b))
        map_add' := fun b₁ b₂ => by rw [TensorProduct.tmul_add, map_add, map_add]
        map_smul' := fun m b => by
          have htmul : ((1 : ℝ) ⊗ₜ[ℤ] (m • b) : TensorProduct ℤ ℝ B) = (m : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] b) := by
            calc ((1 : ℝ) ⊗ₜ[ℤ] (m • b) : TensorProduct ℤ ℝ B)
                = m • ((1 : ℝ) ⊗ₜ[ℤ] b) := (TensorProduct.mk ℤ ℝ B (1 : ℝ)).map_smul m b
              _ = (m • (1 : ℝ)) ⊗ₜ[ℤ] b := TensorProduct.smul_tmul' m (1 : ℝ) b
              _ = ((m : ℝ) * 1) ⊗ₜ[ℤ] b := by rw [zsmul_eq_mul]
              _ = (m : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] b) := (TensorProduct.smul_tmul' (m : ℝ) (1 : ℝ) b).symm
          change ψ (R.mkQ ((1 : ℝ) ⊗ₜ[ℤ] (m • b))) = m • ψ (R.mkQ ((1 : ℝ) ⊗ₜ[ℤ] b))
          rw [htmul, map_smul, map_smul, smul_eq_mul, zsmul_eq_mul] }
    have hφB_ker : LinearMap.ker g ≤ LinearMap.ker φB := fun b hb => by
      rw [hex] at hb; rcases hb with ⟨a, rfl⟩
      show ψ (Submodule.Quotient.mk (1 ⊗ₜ[ℤ] f a)) = 0
      have hmem : (1 : ℝ) ⊗ₜ[ℤ] f a ∈ R := ⟨1 ⊗ₜ[ℤ] a, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero R).mpr hmem, map_zero]
    let φRg : LinearMap.range g →ₗ[ℤ] ℝ :=
      { toFun := fun y => Submodule.liftQ (LinearMap.ker g) φB hφB_ker ((LinearMap.quotKerEquivRange g).symm y)
        map_add' := fun _ _ => by rw [map_add, map_add]
        map_smul' := fun m y => by rw [RingHom.id_apply, map_smul, map_smul] }
    obtain ⟨φC, hφC⟩ := exists_extend_intLinearMap_real (LinearMap.range g) φRg
    have hcomp : φC.comp g = φB := LinearMap.ext fun b => by
      change φC (g b) = φB b; rw [hφC ⟨g b, b, rfl⟩]
      change Submodule.liftQ (LinearMap.ker g) φB hφB_ker ((LinearMap.quotKerEquivRange g).symm ⟨g b, b, rfl⟩) = φB b
      rw [show (LinearMap.quotKerEquivRange g).symm ⟨g b, b, rfl⟩ = Submodule.Quotient.mk b from
        (LinearMap.quotKerEquivRange g).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)]; rfl
    have hψ_eval : evalRealTensor φB = ψ.comp R.mkQ := LinearMap.ext fun y => TensorProduct.induction_on y (by simp)
      (fun r b => by
        change r * ψ (R.mkQ (1 ⊗ₜ[ℤ] b)) = ψ (R.mkQ (r ⊗ₜ[ℤ] b))
        rw [← smul_eq_mul, ← map_smul, ← map_smul]; congr 2
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])
      (fun _ _ h1 h2 => by simp [map_add, h1, h2])
    have h1 : ψ (R.mkQ x) = 1 := by
      have hxS : R.mkQ x ∈ S := Submodule.subset_span (Set.mem_singleton _)
      change ψS (S.projectionOnto T hST (R.mkQ x)) = 1
      rw [Submodule.projectionOnto_apply_left hST ⟨R.mkQ x, hxS⟩]
      have hspec := (Submodule.mem_span_singleton.mp hxS).choose_spec
      exact sub_eq_zero.mp <| (smul_eq_zero.mp (by
        change ((Submodule.mem_span_singleton.mp hxS).choose - 1) • R.mkQ x = 0
        rw [sub_smul, one_smul, hspec, sub_self])).resolve_right hq0
    have h0 : evalRealTensor φC (mapRealTensorMod g x) = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
    rw [evalRealTensor_comp_mapRealTensorMod, hcomp, hψ_eval] at h0
    exact one_ne_zero (h1.symm.trans h0)
  · rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
    refine TensorProduct.induction_on u (by simp) (fun r a => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
    change r ⊗ₜ[ℤ] g (f a) = 0
    have hgf : g (f a) = 0 := LinearMap.mem_ker.mp (hex.symm ▸ ⟨a, rfl⟩)
    rw [hgf, TensorProduct.tmul_zero]

/-! ### 3. Coboundary–Cap–Boundary Adjointness and Oriented Boundary Signature Vanishing -/

/-- Chain-level adjointness relating `intCoboundaryConnect`, `intRelCapRel`, `realCup`, and
`intHomBoundaryConnect`: `⟨α, z ∩ δγ⟩ = (-1)^p * ⟨i^* α ⌣ γ, ∂z⟩`. -/
theorem realKronecker_intRelCapRel_intCoboundaryConnect (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ}
    (α : GeometricBordism.RealCohomology S p) (γ : IntCohomology (A : SSet.{0}) q)
    (z : IntRelHomology S A (p + (q + 1))) :
    realKronecker S p α (intRelCapRel S A z (intCoboundaryConnect S A q γ)) =
      (-1 : ℝ) ^ p * realKronecker (A : SSet.{0}) (p + q)
        (realCup (A : SSet.{0}) (realCohomologyMap A.ι p α) (intToRealCohomology (A : SSet.{0}) q γ))
        (intHomBoundaryConnect S A (p + q) z) := by
  refine Quotient.inductionOn₃' α γ z fun α γ z => ?_
  let γtilde : IntCochain S q := intExtendZero S A q γ.1
  let a := Classical.choose z.2
  have ha : intChainMap A.ι (p + q) a = intBoundary S (p + q) z.1 := Classical.choose_spec z.2
  have hleib := intBoundary_intChainCap S z.1 γtilde
  have h0 : realKroneckerChain S p α.1 (intBoundary S p (intChainCap S (intChainCast S (Nat.add_right_comm p q 1) z.1) γtilde)) = 0 := by
    rw [← realKroneckerChain_coboundary, show realCoboundary S p α.1 = 0 from α.2, map_zero, LinearMap.zero_apply]
  rw [hleib, map_sub, map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, sub_eq_zero] at h0
  have hcap : realKroneckerChain S p α.1 (intChainCap S (intBoundary S (p + q) z.1) γtilde) =
      realKroneckerChain (A : SSet.{0}) (p + q)
        (realCochainCup (A : SSet.{0}) (realCochainMap A.ι p α.1) (intToRealCochain (A : SSet.{0}) q γ.1)) a := by
    rw [← ha, ← intChainMap_intChainCap A.ι a γtilde, intCochainMap_extendZero, realKroneckerChain_chainMap]
    refine Finsupp.induction_linear a (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ r => ?_
    change realKroneckerChain (A : SSet.{0}) p (realCochainMap A.ι p α.1) (intChainCap (A : SSet.{0}) (Finsupp.single σ r) γ.1) = _
    rw [intChainCap_single, realKroneckerChain_single, realKroneckerChain_single]
    change ((γ.1 _ * r : ℤ) : ℝ) * _ = (r : ℝ) * (_ * (γ.1 _ : ℝ))
    push_cast; ring
  change realKroneckerChain S p α.1 (intChainCap S z.1 (intCoboundary S q γtilde)) =
    (-1 : ℝ) ^ p * realKroneckerChain (A : SSet.{0}) (p + q)
      (realCochainCup (A : SSet.{0}) (realCochainMap A.ι p α.1) (intToRealCochain (A : SSet.{0}) q γ.1)) a
  rw [← hcap, h0, ← mul_assoc, ← mul_pow]; norm_num

/-- **Thom's Oriented Boundary Signature Theorem:** if `(W, ∂W)` is a compact Hausdorff smooth
`(4k+1)`-manifold with collared boundary and interior integral orientation `O_int`, then the
topological signature of `(∂W, O_∂)` vanishes. -/
theorem manifoldSignature_eq_zero_of_orientedBoundary (k : ℕ)
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (4 * k))) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 (4 * k)).prod (𝓡∂ 1)) ∞ W]
    (C : TopologicalBoundaryCollar W (((𝓡 (4 * k)).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (4 * k + 1) ↥((((𝓡 (4 * k)).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) :
    manifoldSignature k ↥(((𝓡 (4 * k)).prod (𝓡∂ 1)).boundary W)
      (intCollaredBoundaryOrientation C O_int) = 0 := by
  let bdy := ((𝓡 (4 * k)).prod (𝓡∂ 1)).boundary W
  let O_bdy := intCollaredBoundaryOrientation C O_int
  let iC : C(↥bdy, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hFin : Module.Finite ℝ (IntegralCohomology.RealCohomology ↥bdy (2 * k)) :=
    realCohomology_finite (4 * k) ↥bdy O_bdy (2 * k)
  let eR : IntegralCohomology.RealCohomology ↥bdy (2 * k) ≃ₗ[ℝ] RealSingularCohomology ↥bdy (2 * k) :=
    intTensorRealEquivRealSingular (4 * k) ↥bdy (2 * k)
  let B := realIntersectionForm k ↥bdy O_bdy
  have hsymm := (realIntersectionForm_symm_nondegenerate k ↥bdy O_bdy).1
  have hnondeg := (realIntersectionForm_symm_nondegenerate k ↥bdy O_bdy).2
  let iStarR : RealSingularCohomology W (2 * k) →ₗ[ℝ] RealSingularCohomology ↥bdy (2 * k) :=
    realCohomologyMap (topSSetMap iC) (2 * k)
  let L : Submodule ℝ (IntegralCohomology.RealCohomology ↥bdy (2 * k)) :=
    LinearMap.range (eR.symm.toLinearMap.comp iStarR)
  have hzero_bdy : intTopHomologyMap iC (4 * k) (intManifoldFundamentalClass (4 * k) ↥bdy O_bdy) = 0 := by
    rw [← intCollaredBoundaryFundClass_eq C O_int]
    have hcomp : ∀ z, intHomologyMap (topSSetMap iC) (4 * k) (intHomologyMap (subspaceSSetIso W bdy).inv (4 * k) z) =
        intHomIncl (topSSet W) (subspaceSubcomplex W bdy) (4 * k) z := fun z =>
      Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ (4 * k)) (Subtype.ext (by
        change intChainMap (topSSetMap iC) (4 * k) (intChainMap (subspaceSSetIso W bdy).inv (4 * k) c.1) =
          intChainMap (subspaceSubcomplex W bdy).ι (4 * k) c.1
        exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by
          rw [intChainMap_single, intChainMap_single, intChainMap_single]; rfl))
    change intHomologyMap (topSSetMap iC) (4 * k) (intHomologyMap (subspaceSSetIso W bdy).inv (4 * k) _) = 0
    rw [hcomp]
    exact LinearMap.mem_ker.mp ((intHomPairLES_exact_sub (topSSet W) (subspaceSubcomplex W bdy) (4 * k)).symm ▸
      ⟨intCollaredFundRel C O_int, rfl⟩)
  have hcup_nat : ∀ (α β : RealSingularCohomology W (2 * k)),
      realCup (topSSet ↥bdy) (iStarR α) (iStarR β) = realCohomologyMap (topSSetMap iC) (2 * k + 2 * k) (realCup (topSSet W) α β) :=
    fun α β => Quotient.inductionOn₂' α β fun _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => rfl))
  have hiso : ∀ u ∈ L, ∀ v ∈ L, B u v = 0 := by
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
    rw [realIntersectionForm_eq_realKronecker_realCup]
    change realKronecker (topSSet ↥bdy) (2 * k + 2 * k)
      (realCup (topSSet ↥bdy) (eR (eR.symm (iStarR α))) (eR (eR.symm (iStarR β)))) _ = 0
    rw [eR.apply_symm_apply, eR.apply_symm_apply, hcup_nat, realKronecker_map]
    have hcast : intHomologyMap (topSSetMap iC) (2 * k + 2 * k)
        (intHomologyCast (topSSet ↥bdy) (by omega : 4 * k = 2 * k + 2 * k) (intManifoldFundamentalClass (4 * k) ↥bdy O_bdy)) =
        intHomologyCast (topSSet W) (by omega : 4 * k = 2 * k + 2 * k)
          (intTopHomologyMap iC (4 * k) (intManifoldFundamentalClass (4 * k) ↥bdy O_bdy)) := by
      have : ∀ {m n : ℕ} (h : m = n) (z : IntTopHomology ↥bdy m),
          intHomologyMap (topSSetMap iC) n (intHomologyCast (topSSet ↥bdy) h z) =
          intHomologyCast (topSSet W) h (intHomologyMap (topSSetMap iC) m z) := by rintro _ _ rfl _; rfl
      exact this _ _
    rw [hcast, hzero_bdy, map_zero, map_zero]
  let Lperp : Submodule ℝ (IntegralCohomology.RealCohomology ↥bdy (2 * k)) :=
    { carrier := {v | ∀ u ∈ L, B u v = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun hv₁ hv₂ u hu => by rw [map_add, hv₁ u hu, hv₂ u hu, add_zero]
      smul_mem' := fun c _ hv u hu => by rw [map_smul, hv u hu, smul_zero] }
  have hcoiso : Lperp ≤ L := fun v hv => by
    let eSub : IntCohomology (subspaceSubcomplex W bdy : SSet.{0}) (2 * k) ≃ₗ[ℤ] IntTopCohomology ↥bdy (2 * k) :=
      LinearEquiv.ofLinearMap (intCohomologyMap (subspaceSSetIso W bdy).hom (2 * k))
        (intCohomologyMap (subspaceSSetIso W bdy).inv (2 * k))
        (LinearMap.ext fun y => Quotient.inductionOn' y fun c => congrArg (intCohomologyMk _ _) (Subtype.ext (funext fun σ =>
          congrArg c.1 (congrFun (congrArg (fun f => f.app _) (subspaceSSetIso W bdy).hom_inv_id) σ))))
        (LinearMap.ext fun y => Quotient.inductionOn' y fun c => congrArg (intCohomologyMk _ _) (Subtype.ext (funext fun σ =>
          congrArg c.1 (congrFun (congrArg (fun f => f.app _) (subspaceSSetIso W bdy).inv_hom_id) σ))))
    let δ : IntTopCohomology ↥bdy (2 * k) →ₗ[ℤ] IntTopRelCohomology W bdy (2 * k + 1) :=
      (intCoboundaryConnect (topSSet W) (subspaceSubcomplex W bdy) (2 * k)).comp eSub.symm.toLinearMap
    let D := intCollaredManifold_lefschetzDualityEquiv C O_int (by omega : 2 * k + 1 ≤ 4 * k + 1)
    have hDδ_zero : mapRealTensorMod (D.toLinearMap.comp δ) v = 0 := by
      refine eq_zero_of_evalRealTensor_eq_zero fun φ => ?_
      let φ' : IntTopHomology W (2 * k) →ₗ[ℤ] ℝ :=
        φ.comp (intHomologyCast (topSSet W) (by omega : 2 * k = 4 * k + 1 - (2 * k + 1))).toLinearMap
      obtain ⟨α, hα⟩ := (realKronecker_bijective (topSSet W) (2 * k)).2 φ'
      have heval_eq : ∀ w : IntegralCohomology.RealCohomology ↥bdy (2 * k),
          evalRealTensor φ (mapRealTensorMod (D.toLinearMap.comp δ) w) = B (eR.symm (iStarR α)) w := fun w => by
        refine TensorProduct.induction_on w (by simp) (fun r γ => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
        rw [evalRealTensor_comp_mapRealTensorMod, evalRealTensor_tmul]
        have hcast_eq : ∀ x : IntTopHomology W (2 * k),
            φ (intHomologyCast (topSSet W) (by omega : 2 * k = 4 * k + 1 - (2 * k + 1)) x) =
              realKronecker (topSSet W) (2 * k) α x := fun x => by rw [hα]; rfl
        have hfund_cast : intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) (by omega : 4 * k + 1 = 4 * k + 1 - (2 * k + 1) + (2 * k + 1)) (intCollaredFundRel C O_int) =
            intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) (by omega : 2 * k + (2 * k + 1) = 4 * k + 1 - (2 * k + 1) + (2 * k + 1))
              (intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) (by omega : 4 * k + 1 = 2 * k + (2 * k + 1)) (intCollaredFundRel C O_int)) := by
          have : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (y : IntTopRelHomology W bdy a),
              intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) (h1.trans h2) y =
              intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) h2 (intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) h1 y) := by
            rintro _ _ _ rfl rfl _; rfl
          exact this _ _ _
        have hcap_cast : ∀ {p₁ p₂ q : ℕ} (hp : p₁ = p₂) (z : IntRelHomology (topSSet W) (subspaceSubcomplex W bdy) (p₁ + q))
            (u : IntRelCohomology (topSSet W) (subspaceSubcomplex W bdy) q),
            intRelCapRel (topSSet W) (subspaceSubcomplex W bdy) (intRelHomologyCast _ _ (by omega : p₁ + q = p₂ + q) z) u =
              intHomologyCast (topSSet W) hp (intRelCapRel (topSSet W) (subspaceSubcomplex W bdy) z u) := by
          rintro _ _ _ rfl _ _; rfl
        have hstep : φ (D (δ γ)) =
            realKronecker (topSSet W) (2 * k) α
              (intRelCapRel (topSSet W) (subspaceSubcomplex W bdy)
                (intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) (by omega : 4 * k + 1 = 2 * k + (2 * k + 1)) (intCollaredFundRel C O_int))
                (intCoboundaryConnect (topSSet W) (subspaceSubcomplex W bdy) (2 * k) (eSub.symm γ))) := by
          rw [intCollaredManifold_lefschetzDualityEquiv_apply, hfund_cast,
            hcap_cast (by omega : 2 * k = 4 * k + 1 - (2 * k + 1)), hcast_eq]; rfl
        change r * φ (D (δ γ)) = B (eR.symm (iStarR α)) (r ⊗ₜ[ℤ] γ)
        rw [hstep, realKronecker_intRelCapRel_intCoboundaryConnect]
        have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
        rw [heven, one_mul, realIntersectionForm_eq_realKronecker_realCup]
        change r * realKronecker (subspaceSubcomplex W bdy : SSet.{0}) (2 * k + 2 * k) _ _ =
          realKronecker (topSSet ↥bdy) (2 * k + 2 * k)
            (realCup (topSSet ↥bdy) (eR (eR.symm (iStarR α))) (r • intToRealCohomology (topSSet ↥bdy) (2 * k) γ)) _
        rw [eR.apply_symm_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; congr 1
        have hiso_eq : intHomologyMap (subspaceSSetIso W bdy).inv (2 * k + 2 * k)
            (intHomBoundaryConnect (topSSet W) (subspaceSubcomplex W bdy) (2 * k + 2 * k)
              (intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) (by omega : 4 * k + 1 = 2 * k + (2 * k + 1)) (intCollaredFundRel C O_int))) =
            intHomologyCast (topSSet ↥bdy) (by omega : 4 * k = 2 * k + 2 * k) (intManifoldFundamentalClass (4 * k) ↥bdy O_bdy) := by
          rw [← intCollaredBoundaryFundClass_eq C O_int]
          have hcomm : ∀ {m n : ℕ} (h : m = n) (z : IntTopRelHomology W bdy (m + 1)),
              intHomologyMap (subspaceSSetIso W bdy).inv n (intHomBoundaryConnect (topSSet W) (subspaceSubcomplex W bdy) n (intRelHomologyCast _ _ (by omega) z)) =
              intHomologyCast (topSSet ↥bdy) h (intHomologyMap (subspaceSSetIso W bdy).inv m (intHomBoundaryConnect (topSSet W) (subspaceSubcomplex W bdy) m z)) := by
            rintro _ _ rfl _; rfl
          exact hcomm (by omega : 4 * k = 2 * k + 2 * k) (intCollaredFundRel C O_int)
        rw [← hiso_eq, ← realKronecker_map]
        refine LinearMap.congr_fun (congrArg (realKronecker (subspaceSubcomplex W bdy : SSet.{0}) (2 * k + 2 * k)) ?_) _
        exact Quotient.inductionOn₂' α γ fun _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => rfl))
      rw [heval_eq v]; exact hv _ ⟨α, rfl⟩
    have hδ_zero : mapRealTensorMod δ v = 0 := by
      have h1 : mapRealTensorMod D.toLinearMap (mapRealTensorMod δ v) = 0 := by
        have hcomp : mapRealTensorMod (D.toLinearMap.comp δ) = (mapRealTensorMod D.toLinearMap).comp (mapRealTensorMod δ) :=
          LinearMap.ext fun y => TensorProduct.induction_on y (by simp) (fun _ _ => rfl) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
        rwa [← LinearMap.comp_apply, ← hcomp]
      have hinv : mapRealTensorMod D.symm.toLinearMap (mapRealTensorMod D.toLinearMap (mapRealTensorMod δ v)) = mapRealTensorMod δ v := by
        generalize mapRealTensorMod δ v = y
        exact TensorProduct.induction_on y (by simp) (fun r a => by change r ⊗ₜ[ℤ] D.symm (D a) = r ⊗ₜ[ℤ] a; rw [D.symm_apply_apply])
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      rw [← hinv, h1, map_zero]
    have hker : LinearMap.ker δ = LinearMap.range (intTopCohomologyMap iC (2 * k)) := by
      ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range]
      change intCoboundaryConnect (topSSet W) (subspaceSubcomplex W bdy) (2 * k) (eSub.symm y) = 0 ↔
        ∃ x, intTopCohomologyMap iC (2 * k) x = y
      rw [← LinearMap.mem_ker, intPairLES_exact_sub]; constructor
      · rintro ⟨x, hx⟩; refine ⟨x, eSub.symm.injective ?_⟩
        exact (Quotient.inductionOn' x fun _ => congrArg (intCohomologyMk _ _) (Subtype.ext (funext fun _ => rfl)) :
          eSub.symm (intTopCohomologyMap iC (2 * k) x) = intCohomologyMap (subspaceSubcomplex W bdy).ι (2 * k) x).trans hx
      · rintro ⟨x, rfl⟩
        exact ⟨x, (show eSub.symm (intTopCohomologyMap iC (2 * k) x) = intCohomologyMap (subspaceSubcomplex W bdy).ι (2 * k) x from
          Quotient.inductionOn' x fun _ => congrArg (intCohomologyMk _ _) (Subtype.ext (funext fun _ => rfl))).symm⟩
    obtain ⟨w, hw⟩ : v ∈ LinearMap.range (mapRealTensorMod (intTopCohomologyMap iC (2 * k))) := by
      rw [← mapRealTensorMod_exact _ _ hker]; exact hδ_zero
    refine ⟨intTensorRealToRealSingular W (2 * k) w, ?_⟩
    rw [← hw]; apply eR.injective
    change eR (eR.symm (iStarR (intTensorRealToRealSingular W (2 * k) w))) = eR (mapRealTensorMod (intTopCohomologyMap iC (2 * k)) w)
    rw [eR.apply_symm_apply]
    refine TensorProduct.induction_on w (by simp) (fun r a => ?_)
      (fun _ _ h1 h2 => by simp [map_add, h1, h2])
    change iStarR (r • intToRealCohomology (topSSet W) (2 * k) a) = r • intToRealCohomology (topSSet ↥bdy) (2 * k) (intTopCohomologyMap iC (2 * k) a)
    rw [map_smul]; congr 1
    exact Quotient.inductionOn' a fun _ => congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => rfl))
  let Φ : IntegralCohomology.RealCohomology ↥bdy (2 * k) →ₗ[ℝ] (L →ₗ[ℝ] ℝ) :=
    { toFun := fun v => (B.flip v).comp L.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
  have hkerΦ : LinearMap.ker Φ = Lperp := by
    ext v; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Lperp, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Φ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.flip_apply]
    exact ⟨fun h u hu => h ⟨u, hu⟩, fun h ⟨u, hu⟩ => h u hu⟩
  have hdim : Module.finrank ℝ (IntegralCohomology.RealCohomology ↥bdy (2 * k)) ≤ 2 * Module.finrank ℝ L := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hkerΦ] at hrn
    have hrg : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ L := by
      have h1 := Submodule.finrank_le (LinearMap.range Φ)
      rw [Module.finrank_linearMap_self] at h1; exact h1
    have hle : Module.finrank ℝ Lperp ≤ Module.finrank ℝ L := Submodule.finrank_mono hcoiso
    omega
  exact bilinSignature_eq_zero_of_lagrangian B hsymm hnondeg L hiso hdim

/-! ### 4. Signature Homomorphism on Oriented Bordism Groups and `ℂℙ²` Witnesses -/

private lemma manifoldSignature_empty (k : ℕ) (O : IntManifoldOrientation (4 * k) PEmpty) :
    manifoldSignature k PEmpty O = 0 := by
  have : Module.Finite ℝ (IntegralCohomology.RealCohomology PEmpty (2 * k)) :=
    realCohomology_finite (4 * k) PEmpty O (2 * k)
  have hsub : Subsingleton (IntegralCohomology.RealCohomology PEmpty (2 * k)) := by
    have h0 : Subsingleton (IntTopCohomology PEmpty (2 * k)) := by
      refine ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg (intCohomologyMk _ _) (Subtype.ext (funext fun σ => ?_))⟩
      exact (((TopCat.of PEmpty).toSSetObjEquiv (op ⦋2 * k⦌) σ) (stdSimplexZeroVertex (2 * k))).elim
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := TensorProduct.induction_on x rfl (fun r a => by rw [Subsingleton.elim a 0, TensorProduct.tmul_zero])
      (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    have hy : y = 0 := TensorProduct.induction_on y rfl (fun r a => by rw [Subsingleton.elim a 0, TensorProduct.tmul_zero])
      (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    exact hx.trans hy.symm
  exact bilinSignature_eq_zero_of_lagrangian _ _ _ ⊥
    (fun u hu _ _ => by simp only [Submodule.mem_bot] at hu; rw [hu, map_zero, LinearMap.zero_apply])
    (by rw [Module.finrank_zero_of_subsingleton]; omega)

/-- **Signature Bordism Homomorphism** `σ : Ω_{4k}^{SO}(pt) →+ ℤ`. -/
def signatureBordismHom (k m N : ℕ) (h2 : 2 ≤ 4 * k + m) (hN2 : 4 * k + m + 2 ≤ N) :
    ThetaBordismGroup (4 * k) m N h2 hN2 (orientedStructure m N) PUnit.{1} →+ ℤ where
  toFun := Quotient.lift (fun s => manifoldSignature k s.M (thetaManifoldIntOrientation s)) fun s t ⟨B⟩ => by
    have h0 := manifoldSignature_eq_zero_of_orientedBoundary k (bordismCollar B) (bordismIntOrientation B)
    rw [thetaBordism_boundary_signature_eq B] at h0
    exact sub_eq_zero.mp h0
  map_zero' := manifoldSignature_empty k _
  map_add' a b := Quotient.inductionOn₂ a b fun s t => by
    have : T2Space (s.M ⊕ t.M) := (s.sum (by omega) t).t2M
    exact (congrArg (manifoldSignature k (s.M ⊕ t.M)) (thetaManifoldIntOrientation_sum (by omega) s t)).trans
      (manifoldSignature_sum k s.M t.M (thetaManifoldIntOrientation s) (thetaManifoldIntOrientation t))

@[simp] lemma signatureBordismHom_mk (k m N : ℕ) (h2 : 2 ≤ 4 * k + m) (hN2 : 4 * k + m + 2 ≤ N)
    (s : ThetaSingularManifold (4 * k) m N (by omega) (orientedStructure m N) PUnit.{1}) :
    signatureBordismHom k m N h2 hN2 (ThetaBordismGroup.mk s) =
      manifoldSignature k s.M (thetaManifoldIntOrientation s) := rfl

/-- **Non-vacuous evaluation on `ℂℙ²`:** `signatureBordismHom` sends `[ℂℙ²] ↦ +1`. -/
theorem signatureBordismHom_cp2 (m N : ℕ) (hm : 5 ≤ m) (hN2 : 4 + m + 2 ≤ N) :
    signatureBordismHom 1 m N (by omega) hN2 (ThetaBordismGroup.mk (cp2SOThetaManifold m N hm (by omega))) = 1 := by
  rw [signatureBordismHom_mk, thetaManifoldIntOrientation_cp2]
  exact manifoldSignature_cp2_eq_one

/-- Concrete non-vacuous collared-boundary witness on the product cylinder `ℂℙ² × [0, 1]`:
instantiates `intCollaredBoundaryFundClass_eq` and `manifoldSignature_eq_zero_of_orientedBoundary`
on `ThetaBordism.refl (cp2SOThetaManifold 5 11 _ _)`. -/
theorem cp2_refl_bordism_boundary_witness :
    let s := cp2SOThetaManifold 5 11 (by omega) (by omega)
    let B := ThetaBordism.refl (by omega : 4 + 5 + 1 ≤ 11) s
    intCollaredBoundaryFundClass (bordismCollar B) (bordismIntOrientation B) =
      intManifoldFundamentalClass 4 ↥(((𝓡 4).prod (𝓡∂ 1)).boundary B.Slab)
        (intCollaredBoundaryOrientation (bordismCollar B) (bordismIntOrientation B)) ∧
    manifoldSignature 1 ↥(((𝓡 4).prod (𝓡∂ 1)).boundary B.Slab)
        (intCollaredBoundaryOrientation (bordismCollar B) (bordismIntOrientation B)) = 0 :=
  ⟨intCollaredBoundaryFundClass_eq _ _, manifoldSignature_eq_zero_of_orientedBoundary 1 _ _⟩

end SymmetryPhysics.Topology.GeometricBordism
