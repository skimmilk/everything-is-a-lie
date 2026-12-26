/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCompactMV
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralHomologyMV

/-!
# Integral Five-Lemma, `ℤ`-Graded Homology Mayer–Vietoris, and Three-Set Cycles

1. **Integral 5-lemma and Mayer–Vietoris gluing (`IntMVDualityData`):**
   `intFiveLemma`, `intDualityMap_union_bijective`, and `intDualityMap_biUnion_bijective`.
2. **Signed `ℤ`-graded homology Mayer–Vietoris sequence:** `intMvZHomIncl`, `intMvZHomSum`,
   `intMvZHomDelta` (carrying the sign `(-1)^(p+1)` matching the cap-product boundary formula),
   and exactness at every term.
3. **Small-chains lift and three-set fundamental-cycle decomposition:**
   `exists_intSmall_relCycle` and `exists_intThreeSet_fundCycle`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

lemma intZHomology_subsingleton_of_neg (X : Type) [TopologicalSpace X] {m : ℤ} (hm : m < 0) :
    Subsingleton (IntZHomology X m) := by
  cases m with
  | ofNat n => exact absurd hm (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc n => exact intZHomologyNeg_subsingleton X n

/-! ### 1. Integral 5-Lemma and `IntMVDualityData` -/

/-- Exact five-lemma for `ℤ`-linear maps. -/
lemma intFiveLemma {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [Module ℤ A₁] [AddCommGroup A₂] [Module ℤ A₂] [AddCommGroup A₃] [Module ℤ A₃]
    [AddCommGroup A₄] [Module ℤ A₄] [AddCommGroup A₅] [Module ℤ A₅]
    [AddCommGroup B₁] [Module ℤ B₁] [AddCommGroup B₂] [Module ℤ B₂] [AddCommGroup B₃] [Module ℤ B₃]
    [AddCommGroup B₄] [Module ℤ B₄] [AddCommGroup B₅] [Module ℤ B₅]
    {i₁ : A₁ →ₗ[ℤ] A₂} {i₂ : A₂ →ₗ[ℤ] A₃} {i₃ : A₃ →ₗ[ℤ] A₄} {i₄ : A₄ →ₗ[ℤ] A₅}
    {j₁ : B₁ →ₗ[ℤ] B₂} {j₂ : B₂ →ₗ[ℤ] B₃} {j₃ : B₃ →ₗ[ℤ] B₄} {j₄ : B₄ →ₗ[ℤ] B₅}
    {f₁ : A₁ →ₗ[ℤ] B₁} {f₂ : A₂ →ₗ[ℤ] B₂} {f₃ : A₃ →ₗ[ℤ] B₃} {f₄ : A₄ →ₗ[ℤ] B₄} {f₅ : A₅ →ₗ[ℤ] B₅}
    (hA₂ : LinearMap.ker i₂ = LinearMap.range i₁) (hA₃ : LinearMap.ker i₃ = LinearMap.range i₂)
    (hA₄ : LinearMap.ker i₄ = LinearMap.range i₃)
    (hB₂ : LinearMap.ker j₂ = LinearMap.range j₁) (hB₃ : LinearMap.ker j₃ = LinearMap.range j₂)
    (hB₄ : LinearMap.ker j₄ = LinearMap.range j₃)
    (hc₁ : ∀ x, f₂ (i₁ x) = j₁ (f₁ x)) (hc₂ : ∀ x, f₃ (i₂ x) = j₂ (f₂ x))
    (hc₃ : ∀ x, f₄ (i₃ x) = j₃ (f₃ x)) (hc₄ : ∀ x, f₅ (i₄ x) = j₄ (f₄ x))
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄) (hf₅ : Function.Injective f₅) : Function.Bijective f₃ := by
  refine ⟨(injective_iff_map_eq_zero f₃).mpr fun a ha => ?_, fun b => ?_⟩
  · have h30 : i₃ a = 0 := hf₄.1 (by rw [hc₃, ha, map_zero, map_zero])
    rcases (hA₃ ▸ LinearMap.mem_ker.mpr h30 : a ∈ LinearMap.range i₂) with ⟨a₂, rfl⟩
    have hj20 : j₂ (f₂ a₂) = 0 := by rw [← hc₂, ha]
    rcases (hB₂ ▸ LinearMap.mem_ker.mpr hj20 : f₂ a₂ ∈ LinearMap.range j₁) with ⟨b₁, hb₁⟩
    rcases hf₁ b₁ with ⟨a₁, rfl⟩
    have ha₂ : a₂ = i₁ a₁ := hf₂.1 (by rw [hc₁, hb₁])
    rw [ha₂]; exact LinearMap.mem_ker.mp (hA₂.symm ▸ ⟨a₁, rfl⟩)
  · have hj4 : j₄ (j₃ b) = 0 := LinearMap.mem_ker.mp (hB₄.symm ▸ ⟨b, rfl⟩)
    rcases hf₄.2 (j₃ b) with ⟨a₄, ha₄⟩
    have hi4 : i₄ a₄ = 0 := hf₅ (by rw [hc₄, ha₄, hj4, map_zero])
    rcases (hA₄ ▸ LinearMap.mem_ker.mpr hi4 : a₄ ∈ LinearMap.range i₃) with ⟨a₃, rfl⟩
    have hdiff : j₃ (b - f₃ a₃) = 0 := by rw [map_sub, ← hc₃, ha₄, sub_self]
    rcases (hB₃ ▸ LinearMap.mem_ker.mpr hdiff : b - f₃ a₃ ∈ LinearMap.range j₂) with ⟨b₂, hb₂⟩
    rcases hf₂.2 b₂ with ⟨a₂, rfl⟩
    refine ⟨a₃ + i₂ a₂, ?_⟩; rw [map_add, hc₂, hb₂, add_sub_cancel]

/-- Packaged integral Mayer–Vietoris duality ladder for an open pair `(U, V)`. -/
structure IntMVDualityData {M : Type} [TopologicalSpace M] [T2Space M] {d : ℕ}
    (O : IntOrientationSystem M d) (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) where
  iC : ∀ k : ℕ, IntCompactCohomology (U ∩ V) k →ₗ[ℤ] IntCompactCohomology U k × IntCompactCohomology V k
  jC : ∀ k : ℕ, IntCompactCohomology U k × IntCompactCohomology V k →ₗ[ℤ] IntCompactCohomology (U ∪ V) k
  δC : ∀ k : ℕ, IntCompactCohomology (U ∪ V) k →ₗ[ℤ] IntCompactCohomology (U ∩ V) (k + 1)
  exactC_j : ∀ k : ℕ, LinearMap.ker (jC k) = LinearMap.range (iC k)
  exactC_δ : ∀ k : ℕ, LinearMap.ker (δC k) = LinearMap.range (jC k)
  exactC_i : ∀ k : ℕ, LinearMap.ker (iC (k + 1)) = LinearMap.range (δC k)
  iH : ∀ k : ℕ, IntZHomology ↥(U ∩ V : Set M) ((d : ℤ) - k) →ₗ[ℤ] IntZHomology ↥U ((d : ℤ) - k) × IntZHomology ↥V ((d : ℤ) - k)
  jH : ∀ k : ℕ, IntZHomology ↥U ((d : ℤ) - k) × IntZHomology ↥V ((d : ℤ) - k) →ₗ[ℤ] IntZHomology ↥(U ∪ V : Set M) ((d : ℤ) - k)
  δH : ∀ k : ℕ, IntZHomology ↥(U ∪ V : Set M) ((d : ℤ) - k) →ₗ[ℤ] IntZHomology ↥(U ∩ V : Set M) ((d : ℤ) - ((k + 1 : ℕ) : ℤ))
  exactH_j : ∀ k : ℕ, LinearMap.ker (jH k) = LinearMap.range (iH k)
  exactH_δ : ∀ k : ℕ, LinearMap.ker (δH k) = LinearMap.range (jH k)
  exactH_i : ∀ k : ℕ, LinearMap.ker (iH (k + 1)) = LinearMap.range (δH k)
  comm_i : ∀ (k : ℕ) x, (intDualityMap O U hU k (iC k x).1, intDualityMap O V hV k (iC k x).2) = iH k (intDualityMap O (U ∩ V) (hU.inter hV) k x)
  comm_j : ∀ (k : ℕ) p, intDualityMap O (U ∪ V) (hU.union hV) k (jC k p) = jH k (intDualityMap O U hU k p.1, intDualityMap O V hV k p.2)
  comm_δ : ∀ (k : ℕ) x, intDualityMap O (U ∩ V) (hU.inter hV) (k + 1) (δC k x) = δH k (intDualityMap O (U ∪ V) (hU.union hV) k x)

/-- If `intDualityMap` is bijective on `U`, `V`, and `U ∩ V`, then it is bijective on `U ∪ V`. -/
theorem intDualityMap_union_bijective {M : Type} [TopologicalSpace M] [T2Space M] {d : ℕ}
    (O : IntOrientationSystem M d) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (D : IntMVDualityData O U V hU hV)
    (hDU : ∀ k, Function.Bijective (intDualityMap O U hU k))
    (hDV : ∀ k, Function.Bijective (intDualityMap O V hV k))
    (hDUV : ∀ k, Function.Bijective (intDualityMap O (U ∩ V) (hU.inter hV) k)) :
    ∀ k, Function.Bijective (intDualityMap O (U ∪ V) (hU.union hV) k) := fun k => by
  let fProd : ∀ m, IntCompactCohomology U m × IntCompactCohomology V m →ₗ[ℤ]
      IntZHomology ↥U ((d : ℤ) - m) × IntZHomology ↥V ((d : ℤ) - m) :=
    fun m => LinearMap.prodMap (intDualityMap O U hU m) (intDualityMap O V hV m)
  have hfProd : ∀ m, Function.Bijective (fProd m) := fun m => ⟨fun _ _ h =>
    Prod.ext ((hDU m).1 (congrArg Prod.fst h)) ((hDV m).1 (congrArg Prod.snd h)),
    fun ⟨a, b⟩ => let ⟨x, hx⟩ := (hDU m).2 a; let ⟨y, hy⟩ := (hDV m).2 b; ⟨(x, y), Prod.ext hx hy⟩⟩
  exact intFiveLemma (i₁ := D.iC k) (i₂ := D.jC k) (i₃ := D.δC k) (i₄ := D.iC (k + 1))
    (j₁ := D.iH k) (j₂ := D.jH k) (j₃ := D.δH k) (j₄ := D.iH (k + 1))
    (f₁ := intDualityMap O (U ∩ V) (hU.inter hV) k) (f₂ := fProd k)
    (f₃ := intDualityMap O (U ∪ V) (hU.union hV) k)
    (f₄ := intDualityMap O (U ∩ V) (hU.inter hV) (k + 1)) (f₅ := fProd (k + 1))
    (D.exactC_j k) (D.exactC_δ k) (D.exactC_i k) (D.exactH_j k) (D.exactH_δ k) (D.exactH_i k)
    (fun x => D.comm_i k x) (fun p => D.comm_j k p) (fun x => D.comm_δ k x) (fun x => D.comm_i (k + 1) x)
    (hDUV k).2 (hfProd k) (hDUV (k + 1)) (hfProd (k + 1)).1

lemma intDualityMap_bijective_of_eq {M : Type} [TopologicalSpace M] [T2Space M] {d : ℕ}
    (O : IntOrientationSystem M d) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hEq : U = V) (k : ℕ)
    (h : Function.Bijective (intDualityMap O U hU k)) : Function.Bijective (intDualityMap O V hV k) := by
  subst hEq; exact h

/-- Finite-union induction for `intDualityMap` bijectivity on a `Finset` of open sets. -/
theorem intDualityMap_biUnion_bijective {M : Type} [TopologicalSpace M] [T2Space M] {d : ℕ}
    (O : IntOrientationSystem M d)
    (hMV : ∀ (U V : Set M) (hU : IsOpen U) (hV : IsOpen V), IntMVDualityData O U V hU hV)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (U : ι → Set M) (hUo : ∀ i ∈ s, IsOpen (U i))
    (hBase : ∀ (t : Finset ι), t.Nonempty → (hts : t ⊆ s) →
      ∀ k, Function.Bijective (intDualityMap O (⋂ i ∈ t, U i)
        (isOpen_biInter_finset fun i hi => hUo i (hts hi)) k)) :
    ∀ k, Function.Bijective (intDualityMap O (⋃ i ∈ s, U i)
      (isOpen_biUnion fun i hi => hUo i hi) k) := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    intro k
    exact intDualityMap_bijective_of_eq O isOpen_empty _ (by simp) k (intDualityMap_empty_bijective O k)
  | @insert a s ha ih =>
    have hUa : IsOpen (U a) := hUo a (Finset.mem_insert_self a s)
    have hUs : IsOpen (⋃ i ∈ s, U i) := isOpen_biUnion fun i hi => hUo i (Finset.mem_insert_of_mem hi)
    have hDa : ∀ k, Function.Bijective (intDualityMap O (U a) hUa k) := fun k =>
      intDualityMap_bijective_of_eq O _ hUa (by simp) k
        (hBase {a} (Finset.singleton_nonempty a) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a s)) k)
    have hDs : ∀ k, Function.Bijective (intDualityMap O (⋃ i ∈ s, U i) hUs k) :=
      ih U (fun i hi => hUo i (Finset.mem_insert_of_mem hi)) (fun t ht hts => hBase t ht (hts.trans (Finset.subset_insert a s)))
    have hDinter : ∀ k, Function.Bijective (intDualityMap O (U a ∩ (⋃ i ∈ s, U i)) (hUa.inter hUs) k) := by
      have hIntD := ih (fun i => U a ∩ U i) (fun i hi => hUa.inter (hUo i (Finset.mem_insert_of_mem hi))) (fun t ht hts k => by
        have hEqT : (⋂ i ∈ insert a t, U i) = (⋂ i ∈ t, (U a ∩ U i)) := by
          ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
          exact ⟨fun h i hit => ⟨h a (Or.inl rfl), h i (Or.inr hit)⟩,
            fun h i hi => hi.elim (fun hia => hia ▸ let ⟨j, hjt⟩ := ht; (h j hjt).1) fun hit => (h i hit).2⟩
        exact intDualityMap_bijective_of_eq O _ _ hEqT k
          (hBase (insert a t) (Finset.insert_nonempty a t) (Finset.insert_subset_insert a hts) k))
      intro k; exact intDualityMap_bijective_of_eq O _ (hUa.inter hUs) (by ext x; simp) k (hIntD k)
    intro k
    exact intDualityMap_bijective_of_eq O (hUa.union hUs) _ (by ext x; simp) k
      (intDualityMap_union_bijective O hUa hUs (hMV (U a) (⋃ i ∈ s, U i) hUa hUs) hDa hDs hDinter k)

/-! ### 2. Signed `ℤ`-Graded Homology Mayer–Vietoris Sequence -/

section ZHomMV

variable {M : Type} [TopologicalSpace M]

private def intLinearOfAddHom {A B : Type*} [AddCommGroup A] [mA : Module ℤ A]
    [AddCommGroup B] [mB : Module ℤ B] (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add'
  map_smul' c x := by
    have hA := Subsingleton.elim mA (AddCommGroup.toIntModule A)
    have hB := Subsingleton.elim mB (AddCommGroup.toIntModule B)
    subst hA; subst hB; exact map_zsmul f c x

def intMvZHomIncl {U V : Set M} (d k : ℕ) :
    IntZHomology ↥(U ∩ V : Set M) ((d : ℤ) - k) →ₗ[ℤ]
      IntZHomology ↥U ((d : ℤ) - k) × IntZHomology ↥V ((d : ℤ) - k) :=
  intLinearOfAddHom
    { toFun := fun z => (intZHomologyMap (openIncl Set.inter_subset_left) ((d : ℤ) - k) z,
        intZHomologyMap (openIncl Set.inter_subset_right) ((d : ℤ) - k) z)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _) }

def intMvZHomSum {U V : Set M} (d k : ℕ) :
    IntZHomology ↥U ((d : ℤ) - k) × IntZHomology ↥V ((d : ℤ) - k) →ₗ[ℤ]
      IntZHomology ↥(U ∪ V : Set M) ((d : ℤ) - k) :=
  intLinearOfAddHom
    { toFun := fun p => intZHomologyMap (openIncl Set.subset_union_left) ((d : ℤ) - k) p.1 -
        intZHomologyMap (openIncl Set.subset_union_right) ((d : ℤ) - k) p.2
      map_zero' := by simp
      map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }

def intZHomEquivNat (X : Type) [TopologicalSpace X] {m : ℤ} {n : ℕ} (h : (n : ℤ) = m) :
    IntZHomology X m ≃ₗ[ℤ] IntTopHomology X n :=
  h ▸ intZHomologyOfNatEquiv X n

lemma intZHomEquivNat_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m : ℤ} {n : ℕ} (h : (n : ℤ) = m) (z : IntZHomology X m) :
    intZHomEquivNat Y h (intZHomologyMap f m z) = intTopHomologyMap f n (intZHomEquivNat X h z) := by
  subst h; rfl

/-- Signed `ℤ`-graded homology MV connecting homomorphism `H_{d-k}(U ∪ V; ℤ) →ₗ H_{d-(k+1)}(U ∩ V; ℤ)`,
scaled by `(-1)^(p + 1)` (`p = d - (k + 1)`) so `intDualityMap` commutes on the nose (`+1`). -/
def intMvZHomDelta {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (d k : ℕ) :
    IntZHomology ↥(U ∪ V : Set M) ((d : ℤ) - k) →ₗ[ℤ]
      IntZHomology ↥(U ∩ V : Set M) ((d : ℤ) - ((k + 1 : ℕ) : ℤ)) :=
  if hk : k < d then
    let p := d - (k + 1)
    let hp : (p : ℤ) = (d : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
    let hp1 : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - (k : ℤ) := by omega
    ((intZHomEquivNat ↥(U ∩ V : Set M) hp).symm.toLinearMap.comp
      (((-1 : ℤ) ^ (p + 1)) • intAbsMVConnecting hU hV p)).comp
      (intZHomEquivNat ↥(U ∪ V : Set M) hp1).toLinearMap
  else 0

lemma intZHomEquivNat_mvDelta {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    {d k p : ℕ} (hdp : d = p + (k + 1)) (hp : (p : ℤ) = (d : ℤ) - ((k + 1 : ℕ) : ℤ))
    (hp1 : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - (k : ℤ)) (z : IntZHomology ↥(U ∪ V : Set M) ((d : ℤ) - k)) :
    intZHomEquivNat ↥(U ∩ V : Set M) hp (intMvZHomDelta hU hV d k z) =
      (-1 : ℤ) ^ (p + 1) • intAbsMVConnecting hU hV p (intZHomEquivNat ↥(U ∪ V : Set M) hp1 z) := by
  have hk : k < d := by omega
  have hp_eq : d - (k + 1) = p := by omega
  subst hp_eq
  dsimp only [intMvZHomDelta]; rw [dif_pos hk]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact (intZHomEquivNat ↥(U ∩ V : Set M) hp).apply_symm_apply _

lemma intZHomEquivNat_eq_subEquiv (X : Type) [TopologicalSpace X] {d k n : ℕ}
    (hk : k ≤ d) (hn : d - k = n) (hZ : (n : ℤ) = (d : ℤ) - (k : ℤ)) (z : IntZHomology X ((d : ℤ) - k)) :
    intZHomEquivNat X hZ z = intHomologyCast (topSSet X) hn (intZHomologySubEquiv X hk z) := by
  subst hn; rfl

private lemma ker_negOnePow_smul {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (m : ℕ) (f : A →ₗ[ℤ] B) : LinearMap.ker (((-1 : ℤ) ^ m) • f) = LinearMap.ker f := by
  ext x; simp only [LinearMap.mem_ker]; constructor
  · intro h
    have h' : (-1 : ℤ) ^ m • f x = 0 := h
    have := congrArg (fun v => (-1 : ℤ) ^ m • v) h'
    rw [zsmul_zero, ← mul_zsmul, ← pow_add, show m + m = 2 * m by ring, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_zsmul] at this
    exact this
  · intro h; change (-1 : ℤ) ^ m • f x = 0; rw [h, zsmul_zero]

private lemma range_negOnePow_smul {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (m : ℕ) (f : A →ₗ[ℤ] B) : LinearMap.range (((-1 : ℤ) ^ m) • f) = LinearMap.range f := by
  ext y; simp only [LinearMap.mem_range]; constructor
  · rintro ⟨x, rfl⟩; exact ⟨(-1 : ℤ) ^ m • x, map_zsmul f _ x⟩
  · rintro ⟨x, rfl⟩; refine ⟨(-1 : ℤ) ^ m • x, ?_⟩
    change (-1 : ℤ) ^ m • f ((-1 : ℤ) ^ m • x) = f x
    rw [map_zsmul, ← mul_zsmul, ← pow_add, show m + m = 2 * m by ring, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_zsmul]

lemma intMvZHom_exact_j {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (d k : ℕ) :
    LinearMap.ker (intMvZHomSum (U := U) (V := V) d k) = LinearMap.range (intMvZHomIncl d k) := by
  by_cases hk : k ≤ d
  · let n := d - k; have hn : (n : ℤ) = (d : ℤ) - k := by omega
    let eUV := intZHomEquivNat ↥(U ∩ V : Set M) hn; let eU := intZHomEquivNat ↥U hn
    let eV := intZHomEquivNat ↥V hn; let eW := intZHomEquivNat ↥(U ∪ V : Set M) hn
    ext ⟨a, b⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro h0
      have h1 : intAbsMVSum U V n (eU a, eV b) = 0 := by
        have := congrArg eW h0; rw [map_zero] at this
        change eW (intZHomologyMap _ _ a - intZHomologyMap _ _ b) = 0 at this
        rw [map_sub, intZHomEquivNat_map, intZHomEquivNat_map] at this; exact this
      have hmem : (eU a, eV b) ∈ LinearMap.range (intAbsMVIncl U V n) := by
        rw [← intAbsMV_exact_at_prod hU hV n]; exact LinearMap.mem_ker.mpr h1
      rcases hmem with ⟨c, hc⟩
      refine ⟨eUV.symm c, Prod.ext (eU.injective ?_) (eV.injective ?_)⟩
      · change eU (intZHomologyMap (openIncl Set.inter_subset_left) _ (eUV.symm c)) = eU a
        rw [intZHomEquivNat_map, eUV.apply_symm_apply]; exact congrArg Prod.fst hc
      · change eV (intZHomologyMap (openIncl Set.inter_subset_right) _ (eUV.symm c)) = eV b
        rw [intZHomEquivNat_map, eUV.apply_symm_apply]; exact congrArg Prod.snd hc
    · rintro ⟨c, hc⟩; apply eW.injective; rw [map_zero]
      have h1 : intAbsMVIncl U V n (eUV c) = (eU a, eV b) :=
        Prod.ext (by rw [show a = (intMvZHomIncl d k c).1 from (congrArg Prod.fst hc).symm]; exact (intZHomEquivNat_map _ hn c).symm)
          (by rw [show b = (intMvZHomIncl d k c).2 from (congrArg Prod.snd hc).symm]; exact (intZHomEquivNat_map _ hn c).symm)
      change eW (intZHomologyMap _ _ a - intZHomologyMap _ _ b) = 0
      rw [map_sub, intZHomEquivNat_map, intZHomEquivNat_map]
      exact LinearMap.mem_ker.mp (by rw [intAbsMV_exact_at_prod hU hV n]; exact ⟨eUV c, h1⟩)
  · have := intZHomology_subsingleton_of_neg ↥U (m := (d : ℤ) - k) (by omega)
    have := intZHomology_subsingleton_of_neg ↥V (m := (d : ℤ) - k) (by omega)
    have := intZHomology_subsingleton_of_neg ↥(U ∪ V : Set M) (m := (d : ℤ) - k) (by omega)
    ext ⟨a, b⟩; exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

lemma intMvZHom_exact_δ {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (d k : ℕ) :
    LinearMap.ker (intMvZHomDelta hU hV d k) = LinearMap.range (intMvZHomSum d k) := by
  by_cases hk : k < d
  · let p := d - (k + 1); have hdp : d = p + (k + 1) := by omega
    have hp : (p : ℤ) = (d : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
    have hp1 : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - k := by omega
    let eUV := intZHomEquivNat ↥(U ∩ V : Set M) hp; let eU := intZHomEquivNat ↥U hp1
    let eV := intZHomEquivNat ↥V hp1; let eW := intZHomEquivNat ↥(U ∪ V : Set M) hp1
    ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro h0
      have h1 : ((-1 : ℤ) ^ (p + 1) • intAbsMVConnecting hU hV p) (eW x) = 0 := by
        have := congrArg eUV h0; rwa [map_zero, intZHomEquivNat_mvDelta hU hV hdp hp hp1] at this
      have h2 : eW x ∈ LinearMap.range (intAbsMVSum U V (p + 1)) := by
        rw [← intAbsMV_exact_at_union hU hV p, ← ker_negOnePow_smul (p + 1)]; exact LinearMap.mem_ker.mpr h1
      rcases h2 with ⟨⟨a, b⟩, hab⟩
      refine ⟨(eU.symm a, eV.symm b), eW.injective ?_⟩
      change eW (intZHomologyMap _ _ (eU.symm a) - intZHomologyMap _ _ (eV.symm b)) = eW x
      rw [map_sub, intZHomEquivNat_map, intZHomEquivNat_map, eU.apply_symm_apply, eV.apply_symm_apply]; exact hab
    · rintro ⟨⟨a, b⟩, rfl⟩; apply eUV.injective; rw [map_zero, intZHomEquivNat_mvDelta hU hV hdp hp hp1]
      have h1 : eW (intMvZHomSum d k (a, b)) = intAbsMVSum U V (p + 1) (eU a, eV b) := by
        change eW (intZHomologyMap _ _ a - intZHomologyMap _ _ b) = _
        rw [map_sub, intZHomEquivNat_map, intZHomEquivNat_map]; rfl
      have h0 : intAbsMVConnecting hU hV p (intAbsMVSum U V (p + 1) (eU a, eV b)) = 0 :=
        LinearMap.mem_ker.mp (by rw [intAbsMV_exact_at_union hU hV p]; exact ⟨(eU a, eV b), rfl⟩)
      rw [show eW (intMvZHomSum d k (a, b)) = intAbsMVSum U V (p + 1) (eU a, eV b) from h1, h0, zsmul_zero]
  · by_cases hkeq : k = d
    · subst hkeq
      have hS := intZHomology_subsingleton_of_neg ↥(U ∩ V : Set M) (m := (k : ℤ) - ((k + 1 : ℕ) : ℤ)) (by omega)
      have h0 : ((0 : ℕ) : ℤ) = (k : ℤ) - k := by omega
      let eU := intZHomEquivNat ↥U h0; let eV := intZHomEquivNat ↥V h0; let eW := intZHomEquivNat ↥(U ∪ V : Set M) h0
      ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine ⟨fun _ => ?_, fun _ => hS.elim _ _⟩
      obtain ⟨⟨a, b⟩, hab⟩ := intAbsMVSum_zero_surjective hU hV (eW x)
      refine ⟨(eU.symm a, eV.symm b), eW.injective ?_⟩
      change eW (intZHomologyMap _ _ (eU.symm a) - intZHomologyMap _ _ (eV.symm b)) = eW x
      rw [map_sub, intZHomEquivNat_map, intZHomEquivNat_map, eU.apply_symm_apply, eV.apply_symm_apply]; exact hab
    · have := intZHomology_subsingleton_of_neg ↥(U ∪ V : Set M) (m := (d : ℤ) - k) (by omega)
      have := intZHomology_subsingleton_of_neg ↥(U ∩ V : Set M) (m := (d : ℤ) - ((k + 1 : ℕ) : ℤ)) (by omega)
      ext x; exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

lemma intMvZHom_exact_i {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (d k : ℕ) :
    LinearMap.ker (intMvZHomIncl (U := U) (V := V) d (k + 1)) = LinearMap.range (intMvZHomDelta hU hV d k) := by
  by_cases hk : k < d
  · let p := d - (k + 1); have hdp : d = p + (k + 1) := by omega
    have hp : (p : ℤ) = (d : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
    have hp1 : ((p + 1 : ℕ) : ℤ) = (d : ℤ) - k := by omega
    let eUV := intZHomEquivNat ↥(U ∩ V : Set M) hp; let eU := intZHomEquivNat ↥U hp
    let eV := intZHomEquivNat ↥V hp; let eW := intZHomEquivNat ↥(U ∪ V : Set M) hp1
    ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro h0
      have h1 : intAbsMVIncl U V p (eUV z) = 0 := Prod.ext
        (by change intTopHomologyMap (openIncl Set.inter_subset_left) p (eUV z) = 0; rw [← intZHomEquivNat_map (openIncl Set.inter_subset_left) hp z]; exact (congrArg eU (congrArg Prod.fst h0)).trans (map_zero eU))
        (by change intTopHomologyMap (openIncl Set.inter_subset_right) p (eUV z) = 0; rw [← intZHomEquivNat_map (openIncl Set.inter_subset_right) hp z]; exact (congrArg eV (congrArg Prod.snd h0)).trans (map_zero eV))
      have h2 : eUV z ∈ LinearMap.range (((-1 : ℤ) ^ (p + 1)) • intAbsMVConnecting hU hV p) := by
        rw [range_negOnePow_smul, ← intAbsMV_exact_at_inter hU hV p]; exact LinearMap.mem_ker.mpr h1
      rcases h2 with ⟨w, hw⟩
      refine ⟨eW.symm w, eUV.injective ?_⟩
      rw [intZHomEquivNat_mvDelta hU hV hdp hp hp1, eW.apply_symm_apply]; exact hw
    · rintro ⟨x, rfl⟩
      have h1 : eUV (intMvZHomDelta hU hV d k x) ∈ LinearMap.ker (intAbsMVIncl U V p) := by
        rw [intZHomEquivNat_mvDelta hU hV hdp hp hp1, intAbsMV_exact_at_inter hU hV p, ← range_negOnePow_smul (p + 1)]
        exact ⟨eW x, rfl⟩
      refine Prod.ext (eU.injective ?_) (eV.injective ?_)
      · change eU (intZHomologyMap (openIncl Set.inter_subset_left) _ _) = eU 0
        rw [map_zero, intZHomEquivNat_map]; exact congrArg Prod.fst (LinearMap.mem_ker.mp h1)
      · change eV (intZHomologyMap (openIncl Set.inter_subset_right) _ _) = eV 0
        rw [map_zero, intZHomEquivNat_map]; exact congrArg Prod.snd (LinearMap.mem_ker.mp h1)
  · have := intZHomology_subsingleton_of_neg ↥(U ∩ V : Set M) (m := (d : ℤ) - ((k + 1 : ℕ) : ℤ)) (by omega)
    have := intZHomology_subsingleton_of_neg ↥U (m := (d : ℤ) - ((k + 1 : ℕ) : ℤ)) (by omega)
    have := intZHomology_subsingleton_of_neg ↥V (m := (d : ℤ) - ((k + 1 : ℕ) : ℤ)) (by omega)
    ext z; exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

end ZHomMV

/-! ### 3. Small-Chains Lift and Three-Set Fundamental-Cycle Decomposition -/

lemma intOpenIncl_simplex_inj {M : Type} [TopologicalSpace M] {S T : Set M} (hST : S ⊆ T) (n : ℕ) :
    Function.Injective ((topSSetMap (openIncl hST)).app (op ⦋n⦌)) := fun _ _ hστ =>
  ((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).injective (by
    ext t; exact congrArg (Subtype.val : ↥T → M) (ContinuousMap.congr_fun
      (congrArg ((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌)) hστ) t))

lemma intChainMap_openIncl_inj {M : Type} [TopologicalSpace M] {S T : Set M} (hST : S ⊆ T) (n : ℕ) :
    Function.Injective (intChainMap (topSSetMap (openIncl hST)) n) :=
  Finsupp.mapDomain_injective (intOpenIncl_simplex_inj hST n)

lemma exists_intChain_preimage_openIncl {M : Type} [TopologicalSpace M] {S T : Set M}
    (hST : S ⊆ T) (n : ℕ) (z : IntChain (topSSet ↥T) n)
    (hz : ∀ σ ∈ z.support, Set.range ((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌) σ) ⊆ Subtype.val ⁻¹' S) :
    ∃ c : IntChain (topSSet ↥S) n, intChainMap (topSSetMap (openIncl hST)) n c = z := by
  classical
  have hlift : ∀ σ ∈ z.support, ∃ τ : (topSSet ↥S) _⦋n⦌, (topSSetMap (openIncl hST)).app (op ⦋n⦌) τ = σ := fun σ hσ =>
    ⟨((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun t => ⟨(((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌) σ) t).1, hz σ hσ ⟨t, rfl⟩⟩,
      (continuous_subtype_val.comp ((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌) σ).continuous).subtype_mk _⟩,
      ((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌)).injective (by ext _; rfl)⟩
  refine ⟨z.sum fun σ r => if hσ : σ ∈ z.support then Finsupp.single (hlift σ hσ).choose r else 0, ?_⟩
  rw [map_finsuppSum]; conv_rhs => rw [← Finsupp.sum_single z]
  exact Finsupp.sum_congr fun σ hσ => by rw [dif_pos hσ, intChainMap_single, (hlift σ hσ).choose_spec]

lemma mem_intSubcomplexChains_of_support {X : Type} [TopologicalSpace X] {A : Set X}
    {n : ℕ} {z : IntChain (topSSet X) n}
    (hz : ∀ σ ∈ z.support, Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) ⊆ A) :
    z ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) n := by
  classical
  let mkS (σ : (topSSet X) _⦋n⦌) (hσ : σ ∈ z.support) : (subspaceSubcomplex X A).toSSet _⦋n⦌ := ⟨σ, hz σ hσ⟩
  refine ⟨z.sum fun σ r => if hσ : σ ∈ z.support then Finsupp.single (mkS σ hσ) r else 0, ?_⟩
  rw [map_finsuppSum]; conv_rhs => rw [← Finsupp.sum_single z]
  exact Finsupp.sum_congr fun σ hσ => by rw [dif_pos hσ, intChainMap_single]; rfl

lemma intSubcomplexChains_mono {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {n : ℕ} {z : IntChain (topSSet X) n}
    (hz : z ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) n) :
    z ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X B) n := by
  rcases hz with ⟨a, rfl⟩
  exact ⟨intChainMap (intSubRestrictHom (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X A)
    (A₂ := subspaceSubcomplex X B) (fun _ _ h => h.trans hAB)) n a, by rw [← intChainMap_comp]; rfl⟩

lemma intBoundary_mem_subcomplexChains {S : SSet.{0}} {A : S.Subcomplex} {n : ℕ}
    {z : IntChain S (n + 1)} (hz : z ∈ intSubcomplexChains S A (n + 1)) :
    intBoundary S n z ∈ intSubcomplexChains S A n := by
  rcases hz with ⟨a, rfl⟩; exact ⟨intBoundary (A : SSet.{0}) n a, intChainMap_boundary A.ι n a⟩

lemma intChainMap_intChainCast {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {n m : ℕ} (h : n = m) (z : IntChain S₁ n) :
    intChainMap f m (intChainCast S₁ h z) = intChainCast S₂ h (intChainMap f n z) := by
  subst h; rw [intChainCast_refl, intChainCast_refl]

lemma intSubcomplexChains_cast {S : SSet.{0}} {A : S.Subcomplex} {n m : ℕ} (h : n = m)
    {z : IntChain S n} (hz : z ∈ intSubcomplexChains S A n) :
    intChainCast S h z ∈ intSubcomplexChains S A m := by
  subst h; rw [intChainCast_refl]; exact hz

/-- Every relative integral homology class is represented by a `𝒰`-small relative cycle. -/
lemma exists_intSmall_relCycle {X : Type} [TopologicalSpace X] {A : Set X}
    {ι : Type*} (𝒰 : ι → Set (TopCat.of X)) (hcov : (⋃ i, interior (𝒰 i)) = Set.univ)
    (n : ℕ) (μ : IntTopRelHomology X A n) :
    ∃ z : intRelCycles (topSSet X) (subspaceSubcomplex X A) n,
      intRelHomologyMk (topSSet X) (subspaceSubcomplex X A) n z = μ ∧
      ∀ σ ∈ z.1.support, ∃ i, Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) ⊆ 𝒰 i := by
  classical
  let S_cov := smallSSet (TopCat.of X) 𝒰
  let fIncl : S_cov ⟶ topSSet X := smallSSetIncl (TopCat.of X) 𝒰
  let A_cov : S_cov.Subcomplex :=
    { obj := fun k => {σ | σ.1 ∈ (subspaceSubcomplex X A).obj k}
      map := fun f _ hσ => (subspaceSubcomplex X A).map f hσ }
  let 𝒰A : ι → Set (TopCat.of ↥A) := fun i => Subtype.val ⁻¹' (𝒰 i)
  have hcovA : (⋃ i, interior (𝒰A i)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x.1)
    exact ⟨i, interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage continuous_subtype_val) hi⟩
  let eTopA : ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A :=
    { hom := { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm
                 ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
                  (((TopCat.of X).toSSetObjEquiv m σ.1).continuous).subtype_mk _⟩
               naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
      inv := { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
                 by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
               naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl }
      hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext _; rfl
      inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext _; rfl }
  let eCovA : (A_cov : SSet.{0}) ≅ smallSSet (TopCat.of ↥A) 𝒰A :=
    { hom := { app := fun k => TypeCat.ofHom fun σ => ⟨eTopA.hom.app k ⟨σ.1.1, σ.2⟩, by
                 rcases σ.1.2 with ⟨i, hi⟩; exact ⟨i, fun _ ⟨t, ht⟩ => hi ⟨t, congrArg Subtype.val ht⟩⟩⟩
               naturality := fun _ _ _ => by ext σ; apply Subtype.ext; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
      inv := { app := fun k => TypeCat.ofHom fun τ => ⟨⟨(eTopA.inv.app k τ.1).1, by
                 rcases τ.2 with ⟨i, hi⟩; exact ⟨i, fun _ ⟨t, ht⟩ => by rw [← ht]; exact hi ⟨t, rfl⟩⟩⟩,
                 (eTopA.inv.app k τ.1).2⟩
               naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl }
      hom_inv_id := by ext k ⟨⟨⟨_, _⟩, _⟩, _⟩; apply Subtype.ext; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv k).injective; ext _; rfl
      inv_hom_id := by ext k ⟨_, _⟩; apply Subtype.ext; apply ((TopCat.of ↥A).toSSetObjEquiv k).injective; ext _; rfl }
  let fRestr := intSubRestrictHom fIncl (A₁ := A_cov) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h)
  have hAbij : ∀ m, Function.Bijective (intHomologyMap fRestr m) := fun m => by
    have hEq : fRestr = eCovA.hom ≫ smallSSetIncl (TopCat.of ↥A) 𝒰A ≫ eTopA.inv := by
      ext k ⟨⟨⟨_, _⟩, _⟩, _⟩; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv k).injective; ext _; rfl
    rw [hEq, intHomologyMap_comp, intHomologyMap_comp]
    exact (intHomologyMap_bijective_of_iso eTopA.symm m).comp
      ((intSmallSSetIncl_homology_bijective 𝒰A hcovA m).comp (intHomologyMap_bijective_of_iso eCovA m))
  have hBij := intRelHomologyMap_bijective_of_pair fIncl (A₁ := A_cov) (A₂ := subspaceSubcomplex X A)
    (fun _ _ h => h) (fun m => intSmallSSetIncl_homology_bijective 𝒰 hcov m) hAbij n
  obtain ⟨z0, hz0⟩ := hBij.2 μ
  refine Quotient.inductionOn' z0 (fun zc hzc => ?_) hz0
  refine ⟨⟨intChainMap fIncl n zc.1, ?_⟩, hzc, fun σ hσ => ?_⟩
  · cases n with
    | zero => trivial
    | succ m =>
      change intBoundary (topSSet X) m (intChainMap fIncl (m + 1) zc.1) ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) m
      rw [← intChainMap_boundary]; obtain ⟨a, ha⟩ := zc.2
      exact ⟨intChainMap fRestr m a, by rw [← ha, ← intChainMap_comp, ← intChainMap_comp]; rfl⟩
  · change σ ∈ (Finsupp.mapDomain (fIncl.app (op ⦋n⦌)) zc.1).support at hσ
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ); exact τ.2

private lemma intOpenIncl_relHomology_inj {M : Type} [TopologicalSpace M] [T2Space M]
    {W Y : Set M} (hW : IsOpen W) (hWY : W ⊆ Y) (K : CompactIn W) (n : ℕ) :
    Function.Injective (intTopRelHomologyMap (openIncl hWY) (uCompl_openIncl_mapsTo hWY K) n) := by
  let KY : CompactIn Y := ⟨K.1, K.2.1, K.2.2.trans hWY⟩; let S : Set ↥Y := Subtype.val ⁻¹' W
  have hSopen : IsOpen S := hW.preimage continuous_subtype_val
  have hSexc : Sᶜ ⊆ interior (uCompl Y KY) := by
    have hopen : IsOpen (uCompl Y KY) := K.2.1.isClosed.isOpen_compl.preimage continuous_subtype_val
    rw [hopen.interior_eq]; exact fun y hy hK => hy (K.2.2 hK)
  let ef : C(↥W, ↥S) := ⟨fun w => ⟨⟨w.1, hWY w.2⟩, w.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eg : C(↥S, ↥W) := ⟨fun s => ⟨s.1.1, s.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hfac : (intTopRelHomologyMap (openIncl hWY) (uCompl_openIncl_mapsTo hWY K) n : _ → _) =
      intTopRelHomology_excision_open (A := uCompl Y KY) hSopen hSexc n ∘
        intTopRelHomologyMap (A := uCompl W K) (B := Subtype.val ⁻¹' uCompl Y KY) ef (fun _ hx => hx) n :=
    funext fun z => Quotient.inductionOn' z fun c => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (by
      change intChainMap _ n c.1 = intChainMap _ n (intChainMap _ n c.1); rw [← intChainMap_comp]; rfl))
  rw [hfac]
  exact (intTopRelHomology_excision_open (A := uCompl Y KY) hSopen hSexc n).injective.comp
    (Function.LeftInverse.injective (g := intTopRelHomologyMap (A := Subtype.val ⁻¹' uCompl Y KY) (B := uCompl W K) eg (fun _ hx => hx) n)
      fun z => Quotient.inductionOn' z fun c => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (by
        change intChainMap _ n (intChainMap _ n c.1) = c.1
        rw [← intChainMap_comp, show topSSetMap ef ≫ topSSetMap eg = 𝟙 (topSSet ↥W) from by
          ext _ _; apply ((TopCat.of ↥W).toSSetObjEquiv _).injective; ext _; rfl, intChainMap_id])))

/-- Three-set decomposition of the integral local fundamental class on `(U ∪ V, (U ∪ V) \ (K ∪ L))`. -/
theorem exists_intThreeSet_fundCycle {M : Type} [TopologicalSpace M] [T2Space M]
    {d : ℕ} (O : IntOrientationSystem M d) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (K : CompactIn U) (L : CompactIn V) {p k : ℕ} (hdp : d = p + (k + 1)) :
    ∃ (z : intRelCycles (topSSet ↥(U ∪ V : Set M)) (subspaceSubcomplex ↥(U ∪ V : Set M) (uCompl (U ∪ V) (intCompactUnion K L))) (p + (k + 1)))
      (cUV : intRelCycles (topSSet ↥(U ∩ V : Set M)) (subspaceSubcomplex ↥(U ∩ V : Set M) (uCompl (U ∩ V) (intCompactInter K L))) (p + (k + 1)))
      (cUL : IntChain (topSSet ↥U) (p + (k + 1))) (cVK : IntChain (topSSet ↥V) (p + (k + 1))),
      intRelHomologyMk _ _ (p + (k + 1)) z = intRelHomologyCast _ _ hdp (O.fundClass (U ∪ V) (hU.union hV) (intCompactUnion K L)) ∧
      intRelHomologyMk _ _ (p + (k + 1)) cUV = intRelHomologyCast _ _ hdp (O.fundClass (U ∩ V) (hU.inter hV) (intCompactInter K L)) ∧
      z.1 = intChainMap (topSSetMap (openIncl (Set.inter_subset_left.trans Set.subset_union_left))) (p + (k + 1)) cUV.1 +
        intChainMap (topSSetMap (openIncl Set.subset_union_left)) (p + (k + 1)) cUL +
        intChainMap (topSSetMap (openIncl Set.subset_union_right)) (p + (k + 1)) cVK ∧
      intChainMap (topSSetMap (openIncl Set.subset_union_left)) (p + (k + 1)) cUL ∈
        intSubcomplexChains (topSSet ↥(U ∪ V : Set M)) (subspaceSubcomplex ↥(U ∪ V : Set M) (uCompl (U ∪ V) (intCompactInUnionR L))) (p + (k + 1)) ∧
      intChainMap (topSSetMap (openIncl Set.subset_union_right)) (p + (k + 1)) cVK ∈
        intSubcomplexChains (topSSet ↥(U ∪ V : Set M)) (subspaceSubcomplex ↥(U ∪ V : Set M) (uCompl (U ∪ V) (intCompactInUnionL K))) (p + (k + 1)) := by
  classical
  let X := ↥(U ∪ V : Set M)
  let A : Set X := uCompl (U ∪ V) (intCompactInUnionL K); let B : Set X := uCompl (U ∪ V) (intCompactInUnionR L)
  let iUV : C(↥(U ∩ V : Set M), X) := openIncl (Set.inter_subset_left.trans Set.subset_union_left)
  let 𝒰 : Fin 3 → Set (TopCat.of X) := ![Subtype.val ⁻¹' (U ∩ V), Subtype.val ⁻¹' (U \ L.1), Subtype.val ⁻¹' (V \ K.1)]
  have h𝒰open : ∀ i, IsOpen (𝒰 i) := fun i => by
    fin_cases i
    · exact (hU.inter hV).preimage continuous_subtype_val
    · exact (hU.sdiff L.2.1.isClosed).preimage continuous_subtype_val
    · exact (hV.sdiff K.2.1.isClosed).preimage continuous_subtype_val
  have hcov : (⋃ i, interior (𝒰 i)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxU : x.1 ∈ U
    · by_cases hxV : x.1 ∈ V
      · exact ⟨0, by rw [(h𝒰open 0).interior_eq]; exact ⟨hxU, hxV⟩⟩
      · exact ⟨1, by rw [(h𝒰open 1).interior_eq]; exact ⟨hxU, fun hL => hxV (L.2.2 hL)⟩⟩
    · exact ⟨2, by rw [(h𝒰open 2).interior_eq]; exact ⟨x.2.resolve_left hxU, fun hK => hxU (K.2.2 hK)⟩⟩
  let μX := intRelHomologyCast _ _ hdp (O.fundClass (U ∪ V) (hU.union hV) (intCompactUnion K L))
  obtain ⟨z, hzMk, hzSmall⟩ := exists_intSmall_relCycle 𝒰 hcov (p + (k + 1)) μX
  let P0 (σ : (topSSet X) _⦋p + (k + 1)⦌) : Prop := Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋p + (k + 1)⦌) σ) ⊆ 𝒰 0
  let P1 (σ : (topSSet X) _⦋p + (k + 1)⦌) : Prop := Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋p + (k + 1)⦌) σ) ⊆ 𝒰 1
  let zUV := z.1.filter P0; let zUL := (z.1 - zUV).filter P1; let zVK := (z.1 - zUV) - zUL
  have hzSplit : z.1 = zUV + zUL + zVK := by dsimp only [zVK]; abel
  have hUV_supp : ∀ σ ∈ zUV.support, Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋p + (k + 1)⦌) σ) ⊆ Subtype.val ⁻¹' (U ∩ V) :=
    fun σ hσ => by by_contra hP; exact (Finsupp.mem_support_iff.mp hσ) (Finsupp.filter_apply_neg P0 z.1 hP)
  have hUL_supp : ∀ σ ∈ zUL.support, Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋p + (k + 1)⦌) σ) ⊆ 𝒰 1 :=
    fun σ hσ => by by_contra hP; exact (Finsupp.mem_support_iff.mp hσ) (Finsupp.filter_apply_neg P1 _ hP)
  have hVK_supp : ∀ σ ∈ zVK.support, Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋p + (k + 1)⦌) σ) ⊆ 𝒰 2 := fun σ hσ => by
    have hne : zVK σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    have hnot0 : ¬ P0 σ := fun h0 => hne (by simp only [zVK, zUL, zUV, Finsupp.sub_apply, Finsupp.filter_apply_pos P0 z.1 h0, sub_self, Finsupp.filter_apply, ite_self])
    have hnot1 : ¬ P1 σ := fun h1 => hne (by simp only [zVK, zUL, Finsupp.sub_apply, Finsupp.filter_apply_pos P1 _ h1, sub_self])
    rcases hzSmall σ (Finsupp.mem_support_iff.mpr fun h0 => hne (by simp only [zVK, zUL, zUV, Finsupp.sub_apply, Finsupp.filter_apply, h0, ite_self, sub_self])) with ⟨i, hi⟩
    fin_cases i
    · exact (hnot0 hi).elim
    · exact (hnot1 hi).elim
    · exact hi
  obtain ⟨cUV, hcUV⟩ := exists_intChain_preimage_openIncl (Set.inter_subset_left.trans Set.subset_union_left) _ zUV hUV_supp
  obtain ⟨cUL, hcUL⟩ := exists_intChain_preimage_openIncl (Set.subset_union_left (t := V)) _ zUL (fun σ hσ _ hy => (hUL_supp σ hσ hy).1)
  obtain ⟨cVK, hcVK⟩ := exists_intChain_preimage_openIncl (Set.subset_union_right (s := U)) _ zVK (fun σ hσ _ hy => (hVK_supp σ hσ hy).1)
  have hzUL_B : zUL ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X B) (p + (k + 1)) :=
    mem_intSubcomplexChains_of_support fun σ hσ _ hy => (hUL_supp σ hσ hy).2
  have hzVK_A : zVK ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) (p + (k + 1)) :=
    mem_intSubcomplexChains_of_support fun σ hσ _ hy => (hVK_supp σ hσ hy).2
  have hcUV_cyc : intBoundary (topSSet ↥(U ∩ V : Set M)) (p + k) cUV ∈
      intSubcomplexChains (topSSet ↥(U ∩ V : Set M)) (subspaceSubcomplex ↥(U ∩ V : Set M) (uCompl (U ∩ V) (intCompactInter K L))) (p + k) := by
    have hXbd : intChainMap (topSSetMap iUV) (p + k) (intBoundary (topSSet ↥(U ∩ V : Set M)) (p + k) cUV) ∈
        intSubcomplexChains (topSSet X) (subspaceSubcomplex X (A ∪ B)) (p + k) := by
      rw [intChainMap_boundary]; change intBoundary (topSSet X) (p + k) (intChainMap (topSSetMap iUV) (p + (k + 1)) cUV) ∈ _
      have h1 := congrArg (intBoundary (topSSet X) (p + k)) hzSplit; rw [map_add, map_add] at h1
      have hUVbd : intBoundary (topSSet X) (p + k) zUV =
          intBoundary (topSSet X) (p + k) z.1 - intBoundary (topSSet X) (p + k) zUL - intBoundary (topSSet X) (p + k) zVK := by
        rw [h1]; abel
      rw [hcUV, hUVbd]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (intSubcomplexChains_mono (A := uCompl (U ∪ V) (intCompactUnion K L)) (fun _ hx => Or.inl fun hK => hx (Or.inl hK)) z.2)
        (intSubcomplexChains_mono Set.subset_union_right (intBoundary_mem_subcomplexChains hzUL_B)))
        (intSubcomplexChains_mono Set.subset_union_left (intBoundary_mem_subcomplexChains hzVK_A))
    refine mem_intSubcomplexChains_of_support fun σ hσ y hy => ?_; obtain ⟨a, ha⟩ := hXbd
    have hmem : (topSSetMap iUV).app (op ⦋p + k⦌) σ ∈ (intChainMap (topSSetMap iUV) (p + k) (intBoundary _ (p + k) cUV)).support := by
      rw [Finsupp.mem_support_iff]; intro h0; change Finsupp.mapDomain ((topSSetMap iUV).app (op ⦋p + k⦌)) _ _ = 0 at h0
      rw [Finsupp.mapDomain_apply (intOpenIncl_simplex_inj _ (p + k))] at h0; exact (Finsupp.mem_support_iff.mp hσ) h0
    rw [← ha] at hmem; obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem); obtain ⟨t, rfl⟩ := hy
    have hτ1 : τ.1 = (topSSetMap iUV).app (op ⦋p + k⦌) σ := hτ
    have hτ' := τ.2 (show iUV (((TopCat.of ↥(U ∩ V : Set M)).toSSetObjEquiv (op ⦋p + k⦌) σ) t) ∈ _ from ⟨t, by rw [hτ1]; rfl⟩)
    intro hKL; exact hτ'.elim (fun h1 => h1 hKL.1) (fun h2 => h2 hKL.2)
  refine ⟨z, ⟨cUV, hcUV_cyc⟩, cUL, cVK, hzMk, ?_, by rw [hcUV, hcUL, hcVK]; exact hzSplit, hcUL.symm ▸ hzUL_B, hcVK.symm ▸ hzVK_A⟩
  apply intOpenIncl_relHomology_inj (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (intCompactInter K L) (p + (k + 1))
  let I_UV : CompactIn (U ∪ V) := ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans (Set.inter_subset_left.trans Set.subset_union_left)⟩
  have hIU_le : I_UV ≤ intCompactUnion K L := Set.inter_subset_left.trans Set.subset_union_left
  have hcast : ∀ (m : ℕ) (hm : d = m) (w : IntTopRelHomology ↥(U ∩ V : Set M) (uCompl (U ∩ V) (intCompactInter K L)) d),
      intTopRelHomologyMap iUV (uCompl_openIncl_mapsTo _ (intCompactInter K L)) m (intRelHomologyCast _ _ hm w) =
        intRelHomologyCast _ _ hm (intTopRelHomologyMap iUV (uCompl_openIncl_mapsTo _ (intCompactInter K L)) d w) := by rintro _ rfl _; rfl
  have hcast2 : ∀ (m : ℕ) (hm : d = m) (w : IntTopRelHomology X (uCompl (U ∪ V) (intCompactUnion K L)) d),
      intRelHomologyCast _ _ hm (intTopRelHomologyMap (ContinuousMap.id X) (uCompl_mapsTo (U ∪ V) hIU_le) d w) =
        intTopRelHomologyMap (ContinuousMap.id X) (uCompl_mapsTo (U ∪ V) hIU_le) m (intRelHomologyCast _ _ hm w) := by rintro _ rfl _; rfl
  rw [hcast _ hdp, O.compat_open (U ∩ V) (U ∪ V) (hU.inter hV) (hU.union hV) _ (intCompactInter K L),
    ← O.compat_compact (U ∪ V) (hU.union hV) I_UV (intCompactUnion K L) hIU_le, hcast2 _ hdp]
  change _ = intTopRelHomologyMap (ContinuousMap.id X) (uCompl_mapsTo (U ∪ V) hIU_le) (p + (k + 1)) μX
  rw [← hzMk]; change intRelHomologyMk _ _ _ _ = intRelHomologyMk _ _ _ _; rw [← sub_eq_zero, ← map_sub]
  have hDiffMem : zUV - z.1 ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X (uCompl (U ∪ V) I_UV)) (p + (k + 1)) := by
    rw [show zUV - z.1 = -(zUL + zVK) by rw [hzSplit]; abel]
    exact Submodule.neg_mem _ (Submodule.add_mem _
      (intSubcomplexChains_mono (A := B) (B := uCompl (U ∪ V) I_UV) (fun _ hx hKL => hx hKL.2) hzUL_B)
      (intSubcomplexChains_mono (A := A) (B := uCompl (U ∪ V) I_UV) (fun _ hx hKL => hx hKL.1) hzVK_A))
  obtain ⟨a, ha⟩ := hDiffMem
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨a, Subtype.ext (by
    change intChainMap (subspaceSubcomplex X (uCompl (U ∪ V) I_UV)).ι (p + (k + 1)) a =
      intChainMap (topSSetMap iUV) (p + (k + 1)) cUV - intChainMap (topSSetMap (ContinuousMap.id X)) (p + (k + 1)) z.1
    rw [ha, hcUV, show topSSetMap (ContinuousMap.id X) = 𝟙 (topSSet X) from TopCat.toSSet.map_id _, intChainMap_id])⟩)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
