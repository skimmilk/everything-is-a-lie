/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomologyMV

/-!
# `ℤ`-Graded Homology Mayer–Vietoris Sequence and Small-Chains Fundamental-Cycle Lift

On any locally compact Hausdorff space `M` equipped with a mod-2 orientation system `O`:

1. **`ℤ`-graded homology Mayer–Vietoris sequence:** `zHomEquivMod2Nat`, `mvZHomIncl`,
   `mvZHomSum`, `mvZHomDelta`, and exactness `mvZHom_exact_j`, `mvZHom_exact_δ`,
   and `mvZHom_exact_i`.
2. **Small-chains relative cycle lift:** `exists_small_relCycle` lifts any relative homology
   class to a relative cycle supported on an open cover.
3. **Three-set fundamental-cycle decomposition:** `exists_threeSet_fundCycle` lifts the local
   fundamental class on `(U ∪ V, (U ∪ V) \ (K ∪ L))` to `z = cUV + cUL + cVK` with `cUV`
   representing the local fundamental class on `(U ∩ V, (U ∩ V) \ (K ∩ L))`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

/-! ### 1. `ℤ`-Graded Homology Mayer–Vietoris Sequence -/

/-- Identification of `ZHomology X m` with `Mod2Homology X n` when `(n : ℤ) = m`. -/
def zHomEquivMod2Nat (X : Type) [TopologicalSpace X] {m : ℤ} {n : ℕ} (h : (n : ℤ) = m) :
    ZHomology X m ≃ₗ[ZMod 2] Mod2RelativeHomology.Mod2Homology X n :=
  (h ▸ zHomologyOfNatEquiv X n).trans (topHomologyEquivMod2 X n)

lemma zHomEquivMod2Nat_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m : ℤ} {n : ℕ} (h : (n : ℤ) = m) (z : ZHomology X m) :
    zHomEquivMod2Nat Y h (zHomologyMap f m z) = Mod2RelativeHomology.homologyMap f n (zHomEquivMod2Nat X h z) := by
  subst h; exact topHomologyEquivMod2_natural f n z

lemma zHomology_subsingleton_of_neg (X : Type) [TopologicalSpace X] {m : ℤ} (hm : m < 0) :
    Subsingleton (ZHomology X m) := by
  have hInt : m = Int.negSucc ((-m - 1).toNat) := by omega
  rw [hInt]; exact zHomologyNeg_subsingleton X (-m - 1).toNat

/-- `ℤ`-graded homology Mayer–Vietoris inclusion `H_{d-k}(U ∩ V) →ₗ H_{d-k}(U) × H_{d-k}(V)`. -/
def mvZHomIncl {M : Type} [TopologicalSpace M] {U V : Set M} (d : ℕ) (k : ℤ) :
    ZHomology ↥(U ∩ V : Set M) ((d : ℤ) - k) →ₗ[ZMod 2]
      ZHomology ↥U ((d : ℤ) - k) × ZHomology ↥V ((d : ℤ) - k) :=
  LinearMap.prod (zHomologyMap (openIncl Set.inter_subset_left) ((d : ℤ) - k))
    (zHomologyMap (openIncl Set.inter_subset_right) ((d : ℤ) - k))

/-- `ℤ`-graded homology Mayer–Vietoris sum `H_{d-k}(U) × H_{d-k}(V) →ₗ H_{d-k}(U ∪ V)`. -/
def mvZHomSum {M : Type} [TopologicalSpace M] {U V : Set M} (d : ℕ) (k : ℤ) :
    ZHomology ↥U ((d : ℤ) - k) × ZHomology ↥V ((d : ℤ) - k) →ₗ[ZMod 2]
      ZHomology ↥(U ∪ V : Set M) ((d : ℤ) - k) :=
  LinearMap.coprod (zHomologyMap (openIncl Set.subset_union_left) ((d : ℤ) - k))
    (zHomologyMap (openIncl Set.subset_union_right) ((d : ℤ) - k))

/-- `ℤ`-graded homology Mayer–Vietoris connecting homomorphism `H_{d-k}(U ∪ V) →ₗ H_{d-(k+1)}(U ∩ V)`. -/
def mvZHomDelta {M : Type} [TopologicalSpace M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (d : ℕ) (k : ℤ) :
    ZHomology ↥(U ∪ V : Set M) ((d : ℤ) - k) →ₗ[ZMod 2] ZHomology ↥(U ∩ V : Set M) ((d : ℤ) - (k + 1)) :=
  if hk : k < (d : ℤ) then
    let p := ((d : ℤ) - (k + 1)).toNat
    ((zHomEquivMod2Nat ↥(U ∩ V : Set M) (n := p) (by omega)).symm.toLinearMap.comp
      (absMVConnecting hU hV p)).comp (zHomEquivMod2Nat ↥(U ∪ V : Set M) (n := p + 1) (by omega)).toLinearMap
  else 0

lemma zHomEquivMod2Nat_mvZHomDelta {M : Type} [TopologicalSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) {d k p : ℕ} (hdp : d = p + (k + 1))
    (hpZ : (p : ℤ) = (d : ℤ) - ((k : ℤ) + 1)) (hp1Z : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - (k : ℤ))
    (w : ZHomology ↥(U ∪ V : Set M) ((d : ℤ) - (k : ℤ))) :
    zHomEquivMod2Nat ↥(U ∩ V : Set M) hpZ (mvZHomDelta hU hV d k w) =
      absMVConnecting hU hV p (zHomEquivMod2Nat ↥(U ∪ V : Set M) hp1Z w) := by
  have hkZ : (k : ℤ) < (d : ℤ) := by omega
  have hpt : ((d : ℤ) - ((k : ℤ) + 1)).toNat = p := by omega
  dsimp only [mvZHomDelta]; rw [dif_pos hkZ]
  have haux : ∀ (q : ℕ) (hq : q = p) (h1 : ((q + 1 : ℕ) : ℤ) = (d : ℤ) - (k : ℤ))
      (h2 : (q : ℤ) = (d : ℤ) - ((k : ℤ) + 1)),
      zHomEquivMod2Nat ↥(U ∩ V : Set M) hpZ ((zHomEquivMod2Nat ↥(U ∩ V : Set M) h2).symm
        (absMVConnecting hU hV q (zHomEquivMod2Nat ↥(U ∪ V : Set M) h1 w))) =
      absMVConnecting hU hV p (zHomEquivMod2Nat ↥(U ∪ V : Set M) hp1Z w) := by
    rintro _ rfl _ _; exact (zHomEquivMod2Nat ↥(U ∩ V : Set M) hpZ).apply_symm_apply _
  exact haux _ hpt (by omega) (by omega)

lemma zHomEquivMod2Nat_eq_subEquiv {X : Type} [TopologicalSpace X] {d k n : ℕ}
    (hk : k ≤ d) (hdk : d - k = n) (hnZ : (n : ℤ) = (d : ℤ) - (k : ℤ))
    (w : ZHomology X ((d : ℤ) - (k : ℤ))) :
    zHomEquivMod2Nat X hnZ w =
      topHomologyEquivMod2 X n (Mod2CapProduct.homologyCast (topSSet X) hdk (zHomologySubEquiv X hk w)) := by
  have haux : ∀ (m : ℕ) (hm : d - k = m) (h1 : ((d - k : ℕ) : ℤ) = (d : ℤ) - (k : ℤ))
      (h2 : (m : ℤ) = (d : ℤ) - (k : ℤ)),
      (h2 ▸ zHomologyOfNatEquiv X m) w = Mod2CapProduct.homologyCast (topSSet X) hm ((h1 ▸ zHomologyOfNatEquiv X (d - k)) w) := by
    rintro _ rfl _ _; rfl
  exact congrArg (topHomologyEquivMod2 X n) (haux n hdk (by omega) hnZ)

private lemma ker_eq_range_of_equiv {A₁ A₂ A₃ B₁ B₂ B₃ : Type*}
    [AddCommGroup A₁] [Module (ZMod 2) A₁] [AddCommGroup A₂] [Module (ZMod 2) A₂]
    [AddCommGroup A₃] [Module (ZMod 2) A₃] [AddCommGroup B₁] [Module (ZMod 2) B₁]
    [AddCommGroup B₂] [Module (ZMod 2) B₂] [AddCommGroup B₃] [Module (ZMod 2) B₃]
    {f : A₁ →ₗ[ZMod 2] A₂} {g : A₂ →ₗ[ZMod 2] A₃} {f' : B₁ →ₗ[ZMod 2] B₂} {g' : B₂ →ₗ[ZMod 2] B₃}
    (e₁ : A₁ ≃ₗ[ZMod 2] B₁) (e₂ : A₂ ≃ₗ[ZMod 2] B₂) (e₃ : A₃ ≃ₗ[ZMod 2] B₃)
    (hf : ∀ x, e₂ (f x) = f' (e₁ x)) (hg : ∀ x, e₃ (g x) = g' (e₂ x))
    (hex : LinearMap.range f' = LinearMap.ker g') : LinearMap.ker g = LinearMap.range f := by
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    obtain ⟨b, hb⟩ : e₂ y ∈ LinearMap.range f' := by rw [hex, LinearMap.mem_ker, ← hg, h0, map_zero]
    exact ⟨e₁.symm b, e₂.injective (by rw [hf, e₁.apply_symm_apply, hb])⟩
  · rintro ⟨a, rfl⟩; apply e₃.injective; rw [map_zero, hg, hf]
    have hmem : f' (e₁ a) ∈ LinearMap.ker g' := by rw [← hex]; exact ⟨e₁ a, rfl⟩
    exact LinearMap.mem_ker.mp hmem

theorem mvZHom_exact_j {M : Type} [TopologicalSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (d : ℕ) (k : ℤ) :
    LinearMap.ker (mvZHomSum (U := U) (V := V) d k) = LinearMap.range (mvZHomIncl d k) := by
  by_cases hk : k ≤ (d : ℤ)
  · let n := ((d : ℤ) - k).toNat
    have hn : (n : ℤ) = (d : ℤ) - k := by omega
    exact ker_eq_range_of_equiv (zHomEquivMod2Nat _ hn)
      ((zHomEquivMod2Nat _ hn).prodCongr (zHomEquivMod2Nat _ hn)) (zHomEquivMod2Nat _ hn)
      (fun x ↦ Prod.ext
        (by change zHomEquivMod2Nat ↥U hn (zHomologyMap _ _ x) = _; exact zHomEquivMod2Nat_map (openIncl Set.inter_subset_left) hn x)
        (by change zHomEquivMod2Nat ↥V hn (zHomologyMap _ _ x) = _; exact zHomEquivMod2Nat_map (openIncl Set.inter_subset_right) hn x))
      (fun ⟨a, b⟩ ↦ by change zHomEquivMod2Nat _ hn (zHomologyMap _ _ a + zHomologyMap _ _ b) = _
                       rw [map_add, zHomEquivMod2Nat_map, zHomEquivMod2Nat_map]; rfl)
      (absMV_exact_at_prod hU hV n)
  · have := zHomology_subsingleton_of_neg ↥U (m := (d : ℤ) - k) (by omega)
    have := zHomology_subsingleton_of_neg ↥V (m := (d : ℤ) - k) (by omega)
    have := zHomology_subsingleton_of_neg ↥(U ∪ V : Set M) (m := (d : ℤ) - k) (by omega)
    ext p; exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩

theorem mvZHom_exact_δ {M : Type} [TopologicalSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (d : ℕ) (k : ℤ) :
    LinearMap.ker (mvZHomDelta hU hV d k) = LinearMap.range (mvZHomSum d k) := by
  by_cases hk : k < (d : ℤ)
  · let p := ((d : ℤ) - (k + 1)).toNat
    have hp1 : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - k := by omega
    have hp : (p : ℤ) = (d : ℤ) - (k + 1) := by omega
    exact ker_eq_range_of_equiv ((zHomEquivMod2Nat _ hp1).prodCongr (zHomEquivMod2Nat _ hp1))
      (zHomEquivMod2Nat _ hp1) (zHomEquivMod2Nat _ hp)
      (fun ⟨a, b⟩ ↦ by change zHomEquivMod2Nat _ hp1 (zHomologyMap _ _ a + zHomologyMap _ _ b) = _
                       rw [map_add, zHomEquivMod2Nat_map, zHomEquivMod2Nat_map]; rfl)
      (fun x ↦ by dsimp only [mvZHomDelta]; rw [dif_pos hk]; exact (zHomEquivMod2Nat _ hp).apply_symm_apply _)
      (absMV_exact_at_union hU hV p)
  · by_cases hkd : k = (d : ℤ)
    · have h0 : ((0 : ℕ) : ℤ) = (d : ℤ) - k := by omega
      have hδ0 : mvZHomDelta hU hV d k = 0 := by dsimp only [mvZHomDelta]; rw [dif_neg hk]
      let eU := zHomEquivMod2Nat ↥U h0; let eV := zHomEquivMod2Nat ↥V h0; let eW := zHomEquivMod2Nat ↥(U ∪ V : Set M) h0
      ext x; rw [hδ0]; simp only [LinearMap.ker_zero, Submodule.mem_top, LinearMap.mem_range, true_iff]
      obtain ⟨⟨a, b⟩, hab⟩ := absMVSum_zero_surjective hU hV (eW x)
      refine ⟨(eU.symm a, eV.symm b), eW.injective ?_⟩
      change eW (zHomologyMap _ _ (eU.symm a) + zHomologyMap _ _ (eV.symm b)) = eW x
      rw [map_add, zHomEquivMod2Nat_map, zHomEquivMod2Nat_map, eU.apply_symm_apply, eV.apply_symm_apply]; exact hab
    · have := zHomology_subsingleton_of_neg ↥(U ∪ V : Set M) (m := (d : ℤ) - k) (by omega)
      ext x; exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ by dsimp only [mvZHomDelta]; rw [dif_neg hk]; rfl⟩

theorem mvZHom_exact_i {M : Type} [TopologicalSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (d : ℕ) (k : ℤ) :
    LinearMap.ker (mvZHomIncl (U := U) (V := V) d (k + 1)) = LinearMap.range (mvZHomDelta hU hV d k) := by
  by_cases hk : k < (d : ℤ)
  · let p := ((d : ℤ) - (k + 1)).toNat
    have hp1 : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - k := by omega
    have hp : (p : ℤ) = (d : ℤ) - (k + 1) := by omega
    exact ker_eq_range_of_equiv (zHomEquivMod2Nat _ hp1) (zHomEquivMod2Nat _ hp)
      ((zHomEquivMod2Nat _ hp).prodCongr (zHomEquivMod2Nat _ hp))
      (fun x ↦ by dsimp only [mvZHomDelta]; rw [dif_pos hk]; exact (zHomEquivMod2Nat _ hp).apply_symm_apply _)
      (fun z ↦ Prod.ext
        (by change zHomEquivMod2Nat ↥U hp (zHomologyMap _ _ z) = _; exact zHomEquivMod2Nat_map (openIncl Set.inter_subset_left) hp z)
        (by change zHomEquivMod2Nat ↥V hp (zHomologyMap _ _ z) = _; exact zHomEquivMod2Nat_map (openIncl Set.inter_subset_right) hp z))
      (absMV_exact_at_inter hU hV p)
  · have := zHomology_subsingleton_of_neg ↥(U ∩ V : Set M) (m := (d : ℤ) - (k + 1)) (by omega)
    have := zHomology_subsingleton_of_neg ↥U (m := (d : ℤ) - (k + 1)) (by omega)
    have := zHomology_subsingleton_of_neg ↥V (m := (d : ℤ) - (k + 1)) (by omega)
    ext z; exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-! ### 2. Small-Chains Lift and Three-Set Fundamental-Cycle Decomposition -/

lemma zmod2_mod_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

lemma zmod2_add3_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {w a b c : V}
    (h : w = a + b + c) : a = w + b + c := by
  rw [h]; calc a = a + ((b + b) + (c + c)) := by rw [zmod2_mod_add_self, zmod2_mod_add_self, add_zero, add_zero]
    _ = a + b + c + b + c := by abel

lemma zmod2_add3_eq12 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {w a b c : V}
    (h : w = a + b + c) : a + b = w + c := by
  rw [h]; calc a + b = (a + b) + (c + c) := by rw [zmod2_mod_add_self, add_zero]
    _ = a + b + c + c := by abel

lemma zmod2_add3_eq13 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {w a b c : V}
    (h : w = a + b + c) : a + c = w + b := by
  rw [h]; calc a + c = (a + c) + (b + b) := by rw [zmod2_mod_add_self, add_zero]
    _ = a + b + c + b := by abel

lemma zmod2_mod_sub_eq_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (a b : V) : a - b = a + b := by
  calc a - b = a - b + (b + b) := by rw [zmod2_mod_add_self, add_zero]
    _ = a + b := by abel

lemma exists_small_relCycle {X : Type} [TopologicalSpace X] {A : Set X}
    {ι : Type*} (𝒰 : ι → Set (TopCat.of X)) (hcov : (⋃ i, interior (𝒰 i)) = Set.univ)
    (n : ℕ) (μ : topRelHomology X A n) :
    ∃ z : Mod2CapProduct.relCycles (topSSet X) (subspaceSubcomplex X A) n,
      Mod2CapProduct.relHomologyMk (topSSet X) (subspaceSubcomplex X A) n z = μ ∧
      ∀ σ ∈ z.1.support, ∃ i, Set.range ((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌) σ) ⊆ 𝒰 i := by
  classical
  let S_cov := smallSSet (TopCat.of X) 𝒰
  let fIncl : S_cov ⟶ topSSet X := smallSSetIncl (TopCat.of X) 𝒰
  let A_cov : S_cov.Subcomplex :=
    { obj := fun k ↦ {σ | σ.1 ∈ (subspaceSubcomplex X A).obj k}
      map := fun f σ hσ ↦ (subspaceSubcomplex X A).map f hσ }
  have hSbij : ∀ m, Function.Bijective (Mod2CapProduct.homologyMap fIncl m) := fun m ↦
    ssetHomology_bijective_of_isIso fIncl m
      (inferInstanceAs (IsIso (smallChainsHomologyIso (TopCat.of X) 𝒰 hcov m).hom))
  let 𝒰A : ι → Set (TopCat.of ↥A) := fun i ↦ Subtype.val ⁻¹' (𝒰 i)
  have hcovA : (⋃ i, interior (𝒰A i)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x.1)
    exact ⟨i, interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage continuous_subtype_val) hi⟩
  let eCovA : (A_cov : SSet.{0}) ≅ smallSSet (TopCat.of ↥A) 𝒰A :=
    NatIso.ofComponents (fun k ↦
      { hom := TypeCat.ofHom fun σ ↦
          ⟨(subspaceSSetIso X A).inv.app k ⟨σ.1.1, σ.2⟩, by
            rcases σ.1.2 with ⟨i, hi⟩; exact ⟨i, fun y ⟨t, ht⟩ ↦ hi ⟨t, congrArg Subtype.val ht⟩⟩⟩
        inv := TypeCat.ofHom fun τ ↦
          ⟨⟨(subspaceSSetIso X A).hom.app k τ.1, by
            rcases τ.2 with ⟨i, hi⟩; exact ⟨i, fun y ⟨t, ht⟩ ↦ by rw [← ht]; exact hi ⟨t, rfl⟩⟩⟩,
           ((subspaceSSetIso X A).hom.app k τ.1).2⟩
        hom_inv_id := by ext ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl
        inv_hom_id := by ext ⟨_, _⟩; rfl })
      (fun _ ↦ by ext ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl)
  let fRestr := subRestrictHom fIncl (A₁ := A_cov) (A₂ := subspaceSubcomplex X A) (fun _ _ h ↦ h)
  have hAbij : ∀ m, Function.Bijective (Mod2CapProduct.homologyMap fRestr m) := fun m ↦ by
    have hEq : fRestr = eCovA.hom ≫ smallSSetIncl (TopCat.of ↥A) 𝒰A ≫ (subspaceSSetIso X A).hom := by
      ext k ⟨⟨⟨σ, _⟩, _⟩, _⟩; rfl
    have hIso1 : IsIso (SSet.homologyMap (smallSSetIncl (TopCat.of ↥A) 𝒰A) (ModuleCat.of (ZMod 2) (ZMod 2)) m) :=
      inferInstanceAs (IsIso (smallChainsHomologyIso (TopCat.of ↥A) 𝒰A hcovA m).hom)
    have hIso : IsIso (SSet.homologyMap fRestr (ModuleCat.of (ZMod 2) (ZMod 2)) m) := by
      rw [hEq, SSet.homologyMap_comp, SSet.homologyMap_comp]; exact IsIso.comp_isIso
    exact ssetHomology_bijective_of_isIso fRestr m hIso
  have hCohBij := relCohMapSSet_bijective_of_homology_bijective (A₁ := A_cov) (A₂ := subspaceSubcomplex X A)
    fIncl (fun _ _ h ↦ h) hSbij hAbij n
  obtain ⟨z0, hz0⟩ := relHomMapSSet_surjective_of_coh_injective (A₁ := A_cov) (A₂ := subspaceSubcomplex X A)
    fIncl (fun _ _ h ↦ h) n hCohBij.1 μ
  refine Quotient.inductionOn' z0 (fun zc hzc ↦ ?_) hz0
  refine ⟨⟨Mod2CapProduct.chainMap fIncl n zc.1, ?_⟩, hzc, fun σ hσ ↦ ?_⟩
  · cases n with
    | zero => trivial
    | succ m =>
      change Mod2CapProduct.boundary (topSSet X) m (Mod2CapProduct.chainMap fIncl (m + 1) zc.1) ∈
        Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) m
      rw [← Mod2CapProduct.chainMap_boundary]; obtain ⟨a, ha⟩ := zc.2
      exact ⟨Mod2CapProduct.chainMap fRestr m a, by rw [← ha, ← ssetChainMap_comp, ← ssetChainMap_comp]; rfl⟩
  · change σ ∈ (Finsupp.mapDomain (fIncl.app (op ⦋n⦌)) zc.1).support at hσ
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ); exact τ.2

lemma openIncl_simplex_injective {M : Type} [TopologicalSpace M] {S T : Set M} (hST : S ⊆ T) (n : ℕ) :
    Function.Injective ((topSSetMap (openIncl hST)).app (op ⦋n⦌)) := fun _ _ hστ ↦
  ((TopCat.of ↥S).toSSetObjEquiv (.op ⦋n⦌)).injective (by
    ext t; exact congrArg (Subtype.val : ↥T → M) (ContinuousMap.congr_fun
      (congrArg ((TopCat.of ↥T).toSSetObjEquiv (.op ⦋n⦌)) hστ) t))

lemma chainMap_openIncl_injective {M : Type} [TopologicalSpace M] {S T : Set M} (hST : S ⊆ T) (n : ℕ) :
    Function.Injective (Mod2CapProduct.chainMap (topSSetMap (openIncl hST)) n) := fun _ _ h ↦
  Finsupp.mapDomain_injective (openIncl_simplex_injective hST n) h

lemma exists_chain_preimage_openIncl {M : Type} [TopologicalSpace M] {S T : Set M}
    (hST : S ⊆ T) (n : ℕ) (z : Mod2CapProduct.Mod2Chain (topSSet ↥T) n)
    (hz : ∀ σ ∈ z.support, Set.range ((TopCat.of ↥T).toSSetObjEquiv (.op ⦋n⦌) σ) ⊆ Subtype.val ⁻¹' S) :
    ∃ c : Mod2CapProduct.Mod2Chain (topSSet ↥S) n, Mod2CapProduct.chainMap (topSSetMap (openIncl hST)) n c = z := by
  classical
  have hlift : ∀ σ ∈ z.support, ∃ τ : (topSSet ↥S) _⦋n⦌, (topSSetMap (openIncl hST)).app (op ⦋n⦌) τ = σ := fun σ hσ ↦ by
    let f := (TopCat.of ↥T).toSSetObjEquiv (.op ⦋n⦌) σ
    let g : C(↥(stdSimplex ℝ (Fin (n + 1))), ↥S) :=
      ⟨fun t ↦ ⟨(f t).1, hz σ hσ ⟨t, rfl⟩⟩, (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
    exact ⟨((TopCat.of ↥S).toSSetObjEquiv (.op ⦋n⦌)).symm g, ((TopCat.of ↥T).toSSetObjEquiv (.op ⦋n⦌)).injective (by ext t; rfl)⟩
  refine ⟨z.sum fun σ r ↦ if hσ : σ ∈ z.support then Finsupp.single (hlift σ hσ).choose r else 0, ?_⟩
  rw [map_finsuppSum]; conv_rhs => rw [← Finsupp.sum_single z]
  exact Finsupp.sum_congr fun σ hσ ↦ by rw [dif_pos hσ, Mod2CapProduct.chainMap_single, (hlift σ hσ).choose_spec]

lemma mem_subcomplexChains_of_support {X : Type} [TopologicalSpace X] {A : Set X}
    {n : ℕ} {z : Mod2CapProduct.Mod2Chain (topSSet X) n}
    (hz : ∀ σ ∈ z.support, Set.range ((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌) σ) ⊆ A) :
    z ∈ Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) n := by
  classical
  let mkS (σ : (topSSet X) _⦋n⦌) (hσ : σ ∈ z.support) : (subspaceSubcomplex X A).toSSet _⦋n⦌ := ⟨σ, hz σ hσ⟩
  refine ⟨z.sum fun σ r ↦ if hσ : σ ∈ z.support then Finsupp.single (mkS σ hσ) r else 0, ?_⟩
  rw [map_finsuppSum]; conv_rhs => rw [← Finsupp.sum_single z]
  exact Finsupp.sum_congr fun σ hσ ↦ by rw [dif_pos hσ, Mod2CapProduct.chainMap_single]; rfl

lemma subcomplexChains_mono {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {n : ℕ} {z : Mod2CapProduct.Mod2Chain (topSSet X) n}
    (hz : z ∈ Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) n) :
    z ∈ Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X B) n := by
  rcases hz with ⟨a, rfl⟩
  exact ⟨Mod2CapProduct.chainMap (subRestrictHom (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X A)
    (A₂ := subspaceSubcomplex X B) (fun _ _ h ↦ h.trans hAB)) n a, by rw [← ssetChainMap_comp]; rfl⟩

lemma boundary_mem_subcomplexChains {S : SSet.{0}} {A : S.Subcomplex} {n : ℕ}
    {z : Mod2CapProduct.Mod2Chain S (n + 1)} (hz : z ∈ Mod2CapProduct.subcomplexChains S A (n + 1)) :
    Mod2CapProduct.boundary S n z ∈ Mod2CapProduct.subcomplexChains S A n := by
  rcases hz with ⟨a, rfl⟩; exact ⟨Mod2CapProduct.boundary (A : SSet.{0}) n a, Mod2CapProduct.chainMap_boundary A.ι n a⟩

lemma topRelHomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) (n : ℕ) (z : topRelHomology X A n) :
    topRelHomologyMap g hg n (topRelHomologyMap f hf n z) = topRelHomologyMap (g.comp f) (hg.comp hf) n z :=
  Quotient.inductionOn' z fun _ ↦ by
    change Mod2CapProduct.relHomologyMk _ _ n _ = Mod2CapProduct.relHomologyMk _ _ n _
    congr 1; apply Subtype.ext; change Mod2CapProduct.chainMap _ n (Mod2CapProduct.chainMap _ n _) = _
    rw [← ssetChainMap_comp]; rfl

lemma openIncl_relHomology_injective {M : Type} [TopologicalSpace M] [T2Space M]
    {W Y : Set M} (hW : IsOpen W) (hWY : W ⊆ Y) (K : CompactIn W) (n : ℕ) :
    Function.Injective (topRelHomologyMap (openIncl hWY) (uCompl_openIncl_mapsTo hWY K) n) := by
  let KY : CompactIn Y := ⟨K.1, K.2.1, K.2.2.trans hWY⟩; let S : Set ↥Y := Subtype.val ⁻¹' W
  have hSopen : IsOpen S := hW.preimage continuous_subtype_val
  have hSexc : Sᶜ ⊆ interior (uCompl Y KY) := by
    have hopen : IsOpen (uCompl Y KY) := K.2.1.isClosed.isOpen_compl.preimage continuous_subtype_val
    rw [hopen.interior_eq]; exact fun y hy hK ↦ hy (K.2.2 hK)
  let ef : C(↥W, ↥S) := ⟨fun w ↦ ⟨⟨w.1, hWY w.2⟩, w.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eg : C(↥S, ↥W) := ⟨fun s ↦ ⟨s.1.1, s.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hfg : Set.MapsTo ef (uCompl W K) (Subtype.val ⁻¹' uCompl Y KY) := fun _ hx ↦ hx
  have hgf : Set.MapsTo eg (Subtype.val ⁻¹' uCompl Y KY) (uCompl W K) := fun _ hx ↦ hx
  have hincl : Set.MapsTo (Mod2RelativeHomology.subspaceInclusion S) (Subtype.val ⁻¹' uCompl Y KY) (uCompl Y KY) := fun _ hx ↦ hx
  have hfac : (topRelHomologyMap (openIncl hWY) (uCompl_openIncl_mapsTo hWY K) n : _ → _) =
      topRelHomologyMap (Mod2RelativeHomology.subspaceInclusion S) hincl n ∘ topRelHomologyMap ef hfg n :=
    funext fun z ↦ by change _ = topRelHomologyMap _ hincl n (topRelHomologyMap ef hfg n z); rw [topRelHomologyMap_comp]; rfl
  rw [hfac]
  exact (topRelHomology_excision_open (A := uCompl Y KY) hSopen hSexc n).injective.comp
    (Function.LeftInverse.injective (g := topRelHomologyMap eg hgf n) fun z ↦ by
      rw [topRelHomologyMap_comp]; exact Quotient.inductionOn' z fun _ ↦ by
        change Mod2CapProduct.relHomologyMk _ _ n _ = Mod2CapProduct.relHomologyMk _ _ n _
        congr 1; apply Subtype.ext; exact ssetChainMap_id (topSSet ↥W) n _)

/-- Three-set decomposition of the local fundamental class on `(U ∪ V, (U ∪ V) \ (K ∪ L))`. -/
theorem exists_threeSet_fundCycle {M : Type} [TopologicalSpace M] [T2Space M]
    {d : ℕ} (O : Mod2OrientationSystem M d) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (K : CompactIn U) (L : CompactIn V) {p k : ℕ} (hdp : d = p + (k + 1)) :
    ∃ (z : Mod2CapProduct.relCycles (topSSet ↥(U ∪ V : Set M)) (subspaceSubcomplex ↥(U ∪ V : Set M) (uCompl (U ∪ V) (compactUnion K L))) (p + (k + 1)))
      (cUV : Mod2CapProduct.relCycles (topSSet ↥(U ∩ V : Set M)) (subspaceSubcomplex ↥(U ∩ V : Set M) (uCompl (U ∩ V) (compactInter K L))) (p + (k + 1)))
      (cUL : Mod2CapProduct.Mod2Chain (topSSet ↥U) (p + (k + 1)))
      (cVK : Mod2CapProduct.Mod2Chain (topSSet ↥V) (p + (k + 1))),
      Mod2CapProduct.relHomologyMk _ _ (p + (k + 1)) z = Mod2CapProduct.relHomologyCast _ _ hdp (O.fundClass (U ∪ V) (hU.union hV) (compactUnion K L)) ∧
      Mod2CapProduct.relHomologyMk _ _ (p + (k + 1)) cUV = Mod2CapProduct.relHomologyCast _ _ hdp (O.fundClass (U ∩ V) (hU.inter hV) (compactInter K L)) ∧
      z.1 = Mod2CapProduct.chainMap (topSSetMap (openIncl (Set.inter_subset_left.trans Set.subset_union_left))) (p + (k + 1)) cUV.1 +
        Mod2CapProduct.chainMap (topSSetMap (openIncl Set.subset_union_left)) (p + (k + 1)) cUL +
        Mod2CapProduct.chainMap (topSSetMap (openIncl Set.subset_union_right)) (p + (k + 1)) cVK ∧
      Mod2CapProduct.chainMap (topSSetMap (openIncl Set.subset_union_left)) (p + (k + 1)) cUL ∈
        Mod2CapProduct.subcomplexChains (topSSet ↥(U ∪ V : Set M)) (subspaceSubcomplex ↥(U ∪ V : Set M) (uCompl (U ∪ V) (compactInUnionR L))) (p + (k + 1)) ∧
      Mod2CapProduct.chainMap (topSSetMap (openIncl Set.subset_union_right)) (p + (k + 1)) cVK ∈
        Mod2CapProduct.subcomplexChains (topSSet ↥(U ∪ V : Set M)) (subspaceSubcomplex ↥(U ∪ V : Set M) (uCompl (U ∪ V) (compactInUnionL K))) (p + (k + 1)) := by
  classical
  let X := ↥(U ∪ V : Set M)
  let A : Set X := uCompl (U ∪ V) (compactInUnionL K); let B : Set X := uCompl (U ∪ V) (compactInUnionR L)
  let iUV : C(↥(U ∩ V : Set M), X) := openIncl (Set.inter_subset_left.trans Set.subset_union_left)
  let 𝒰 : Fin 3 → Set (TopCat.of X) := ![Subtype.val ⁻¹' (U ∩ V), Subtype.val ⁻¹' (U \ L.1), Subtype.val ⁻¹' (V \ K.1)]
  have h𝒰open : ∀ i, IsOpen (𝒰 i) := fun i ↦ by
    fin_cases i
    · exact (hU.inter hV).preimage continuous_subtype_val
    · exact (hU.sdiff L.2.1.isClosed).preimage continuous_subtype_val
    · exact (hV.sdiff K.2.1.isClosed).preimage continuous_subtype_val
  have hcov : (⋃ i, interior (𝒰 i)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxU : x.1 ∈ U
    · by_cases hxV : x.1 ∈ V
      · exact ⟨0, by rw [(h𝒰open 0).interior_eq]; exact ⟨hxU, hxV⟩⟩
      · exact ⟨1, by rw [(h𝒰open 1).interior_eq]; exact ⟨hxU, fun hL ↦ hxV (L.2.2 hL)⟩⟩
    · exact ⟨2, by rw [(h𝒰open 2).interior_eq]; exact ⟨x.2.resolve_left hxU, fun hK ↦ hxU (K.2.2 hK)⟩⟩
  let μX : topRelHomology X (uCompl (U ∪ V) (compactUnion K L)) (p + (k + 1)) :=
    Mod2CapProduct.relHomologyCast _ _ hdp (O.fundClass (U ∪ V) (hU.union hV) (compactUnion K L))
  obtain ⟨z, hzMk, hzSmall⟩ := exists_small_relCycle 𝒰 hcov (p + (k + 1)) μX
  let P0 (σ : (topSSet X) _⦋p + (k + 1)⦌) : Prop := Set.range ((TopCat.of X).toSSetObjEquiv (.op ⦋p + (k + 1)⦌) σ) ⊆ 𝒰 0
  let P1 (σ : (topSSet X) _⦋p + (k + 1)⦌) : Prop := Set.range ((TopCat.of X).toSSetObjEquiv (.op ⦋p + (k + 1)⦌) σ) ⊆ 𝒰 1
  let zUV := z.1.filter P0; let zUL := (z.1 - zUV).filter P1; let zVK := (z.1 - zUV) - zUL
  have hzSplit : z.1 = zUV + zUL + zVK := by dsimp only [zVK]; abel
  have hUV_supp : ∀ σ ∈ zUV.support, Set.range ((TopCat.of X).toSSetObjEquiv (.op ⦋p + (k + 1)⦌) σ) ⊆ Subtype.val ⁻¹' (U ∩ V) :=
    fun σ hσ ↦ by by_contra hP; exact (Finsupp.mem_support_iff.mp hσ) (Finsupp.filter_apply_neg P0 z.1 hP)
  have hUL_supp : ∀ σ ∈ zUL.support, Set.range ((TopCat.of X).toSSetObjEquiv (.op ⦋p + (k + 1)⦌) σ) ⊆ 𝒰 1 :=
    fun σ hσ ↦ by by_contra hP; exact (Finsupp.mem_support_iff.mp hσ) (Finsupp.filter_apply_neg P1 _ hP)
  have hVK_supp : ∀ σ ∈ zVK.support, Set.range ((TopCat.of X).toSSetObjEquiv (.op ⦋p + (k + 1)⦌) σ) ⊆ 𝒰 2 := fun σ hσ ↦ by
    have hne : zVK σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    have hnot0 : ¬ P0 σ := fun h0 ↦ hne (by simp only [zVK, zUL, zUV, Finsupp.sub_apply, Finsupp.filter_apply_pos P0 z.1 h0, sub_self, Finsupp.filter_apply, ite_self])
    have hnot1 : ¬ P1 σ := fun h1 ↦ hne (by simp only [zVK, zUL, Finsupp.sub_apply, Finsupp.filter_apply_pos P1 _ h1, sub_self])
    rcases hzSmall σ (Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp only [zVK, zUL, zUV, Finsupp.sub_apply, Finsupp.filter_apply, h0, ite_self, sub_self])) with ⟨i, hi⟩
    fin_cases i
    · exact (hnot0 hi).elim
    · exact (hnot1 hi).elim
    · exact hi
  obtain ⟨cUV, hcUV⟩ := exists_chain_preimage_openIncl (Set.inter_subset_left.trans Set.subset_union_left) _ zUV hUV_supp
  obtain ⟨cUL, hcUL⟩ := exists_chain_preimage_openIncl (Set.subset_union_left (t := V)) _ zUL (fun σ hσ y hy ↦ (hUL_supp σ hσ hy).1)
  obtain ⟨cVK, hcVK⟩ := exists_chain_preimage_openIncl (Set.subset_union_right (s := U)) _ zVK (fun σ hσ y hy ↦ (hVK_supp σ hσ hy).1)
  have hzUL_B : zUL ∈ Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X B) (p + (k + 1)) :=
    mem_subcomplexChains_of_support fun σ hσ y hy ↦ (hUL_supp σ hσ hy).2
  have hzVK_A : zVK ∈ Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) (p + (k + 1)) :=
    mem_subcomplexChains_of_support fun σ hσ y hy ↦ (hVK_supp σ hσ hy).2
  have hcUV_cyc : Mod2CapProduct.boundary (topSSet ↥(U ∩ V : Set M)) (p + k) cUV ∈
      Mod2CapProduct.subcomplexChains (topSSet ↥(U ∩ V : Set M)) (subspaceSubcomplex ↥(U ∩ V : Set M) (uCompl (U ∩ V) (compactInter K L))) (p + k) := by
    have hXbd : Mod2CapProduct.chainMap (topSSetMap iUV) (p + k) (Mod2CapProduct.boundary (topSSet ↥(U ∩ V : Set M)) (p + k) cUV) ∈
        Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X (A ∪ B)) (p + k) := by
      rw [Mod2CapProduct.chainMap_boundary]
      change Mod2CapProduct.boundary (topSSet X) (p + k) (Mod2CapProduct.chainMap (topSSetMap iUV) (p + (k + 1)) cUV) ∈ _
      have h1 := congrArg (Mod2CapProduct.boundary (topSSet X) (p + k)) hzSplit
      rw [map_add, map_add] at h1
      rw [hcUV, zmod2_add3_eq h1]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (subcomplexChains_mono (A := uCompl (U ∪ V) (compactUnion K L)) (fun _ hx ↦ Or.inl fun hK ↦ hx (Or.inl hK)) z.2)
        (subcomplexChains_mono Set.subset_union_right (boundary_mem_subcomplexChains hzUL_B)))
        (subcomplexChains_mono Set.subset_union_left (boundary_mem_subcomplexChains hzVK_A))
    refine mem_subcomplexChains_of_support fun σ hσ y hy ↦ ?_; obtain ⟨a, ha⟩ := hXbd
    have hmem : (topSSetMap iUV).app (op ⦋p + k⦌) σ ∈ (Mod2CapProduct.chainMap (topSSetMap iUV) (p + k) (Mod2CapProduct.boundary _ (p + k) cUV)).support := by
      rw [Finsupp.mem_support_iff]; intro h0; change Finsupp.mapDomain ((topSSetMap iUV).app (op ⦋p + k⦌)) _ _ = 0 at h0
      rw [Finsupp.mapDomain_apply (openIncl_simplex_injective _ (p + k))] at h0; exact (Finsupp.mem_support_iff.mp hσ) h0
    rw [← ha] at hmem; change _ ∈ (Finsupp.mapDomain ((subspaceSubcomplex X (A ∪ B)).ι.app (op ⦋p + k⦌)) a).support at hmem
    obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem); obtain ⟨t, rfl⟩ := hy
    have hτ1 : τ.1 = (topSSetMap iUV).app (op ⦋p + k⦌) σ := hτ
    have hτ' := τ.2 (show iUV (((TopCat.of ↥(U ∩ V : Set M)).toSSetObjEquiv (.op ⦋p + k⦌) σ) t) ∈ _ from ⟨t, by rw [hτ1]; rfl⟩)
    intro hKL; exact hτ'.elim (fun h1 ↦ h1 hKL.1) (fun h2 ↦ h2 hKL.2)
  refine ⟨z, ⟨cUV, hcUV_cyc⟩, cUL, cVK, hzMk, ?_, by rw [hcUV, hcUL, hcVK]; exact hzSplit, hcUL.symm ▸ hzUL_B, hcVK.symm ▸ hzVK_A⟩
  apply openIncl_relHomology_injective (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (compactInter K L) (p + (k + 1))
  let I_UV : CompactIn (U ∪ V) := ⟨(compactInter K L).1, (compactInter K L).2.1, (compactInter K L).2.2.trans (Set.inter_subset_left.trans Set.subset_union_left)⟩
  have hIU_le : I_UV ≤ compactUnion K L := Set.inter_subset_left.trans Set.subset_union_left
  have hcast : ∀ (m : ℕ) (hm : d = m) (w : topRelHomology ↥(U ∩ V : Set M) (uCompl (U ∩ V) (compactInter K L)) d),
      topRelHomologyMap iUV (uCompl_openIncl_mapsTo _ (compactInter K L)) m (Mod2CapProduct.relHomologyCast _ _ hm w) =
        Mod2CapProduct.relHomologyCast _ _ hm (topRelHomologyMap iUV (uCompl_openIncl_mapsTo _ (compactInter K L)) d w) := by rintro _ rfl _; rfl
  have hcast2 : ∀ (m : ℕ) (hm : d = m) (w : topRelHomology X (uCompl (U ∪ V) (compactUnion K L)) d),
      Mod2CapProduct.relHomologyCast _ _ hm (topRelHomologyMap (ContinuousMap.id X) (uCompl_mapsTo (U ∪ V) hIU_le) d w) =
      topRelHomologyMap (ContinuousMap.id X) (uCompl_mapsTo (U ∪ V) hIU_le) m (Mod2CapProduct.relHomologyCast _ _ hm w) := by rintro _ rfl _; rfl
  rw [hcast _ hdp, O.compat_open (U ∩ V) (U ∪ V) (hU.inter hV) (hU.union hV) _ (compactInter K L),
    ← O.compat_compact (U ∪ V) (hU.union hV) I_UV (compactUnion K L) hIU_le, hcast2 _ hdp]
  change _ = topRelHomologyMap (ContinuousMap.id X) (uCompl_mapsTo (U ∪ V) hIU_le) (p + (k + 1)) μX
  rw [← hzMk]; change Mod2CapProduct.relHomologyMk _ _ _ _ = Mod2CapProduct.relHomologyMk _ _ _ _
  rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have hDiffMem : zUV - z.1 ∈ Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) I_UV)) (p + (k + 1)) := by
    have hEq : zUV - z.1 = zUL + zVK := by
      rw [zmod2_mod_sub_eq_add, hzSplit]
      calc zUV + (zUV + zUL + zVK) = (zUV + zUV) + (zUL + zVK) := by abel
        _ = zUL + zVK := by rw [zmod2_mod_add_self, zero_add]
    rw [hEq]
    exact Submodule.add_mem _
      (subcomplexChains_mono (A := B) (B := uCompl (U ∪ V) I_UV) (fun _ hx hKL ↦ hx hKL.2) hzUL_B)
      (subcomplexChains_mono (A := A) (B := uCompl (U ∪ V) I_UV) (fun _ hx hKL ↦ hx hKL.1) hzVK_A)
  obtain ⟨a, ha⟩ := hDiffMem
  exact Submodule.mem_sup_right ⟨a, Subtype.ext (by
    change Mod2CapProduct.chainMap (subspaceSubcomplex X (uCompl (U ∪ V) I_UV)).ι (p + (k + 1)) a =
      Mod2CapProduct.chainMap (topSSetMap iUV) (p + (k + 1)) cUV - Mod2CapProduct.chainMap (𝟙 (topSSet X)) (p + (k + 1)) z.1
    rw [ha, hcUV, ssetChainMap_id])⟩

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
