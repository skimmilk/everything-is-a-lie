# Verified Geometric Topology Theorem Index

Exact Lean 4 statements for the headline results in the standalone `GeometricBordism` Lake target (`lean/SymmetryPhysics/Topology/GeometricBordism/`). Every signature below is extracted verbatim from its source file; all declarations compile with zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

**Scope notes:**
- General `θ`-bordism `ThetaBordismGroup` and its Pontryagin–Thom isomorphism apply to every `SO(N)`-equivariant tangential structure (`[SOEquivariantStructure θ]`, covering `O, SO, Spin, Spinᶜ, Pin⁺, Pin⁻`), for closed manifolds embedded in codimension `k`.
- Intrinsic and embedded Spin bordism are proved equivalent in dimension `1` (`spinBordism1ToThetaHom_bijective`); in dimension `5`, the geometric theorem proves `Ω₅^{Spin}(ℍℙⁿ) ≅ ℤ₂` (`n ≥ 2`, with `ℍℙⁿ` standing in for `BSU(2)` through degree `4n + 3 ≥ 11`) for embedded codimension-`k` Spin manifolds (`k ≥ 8`) and equates its order to the `SU(2)` row of `SpinBordismAnomalies.spinBordism5`.

---

## Unoriented Bordism and Mod-2 Cohomology

Unoriented bordism `𝔑ₙ(X)` of compact Hausdorff smooth manifolds (built on Mathlib's `SingularManifold`), the mod-2 singular cohomology ring, and topological Steenrod squares `Sq^k`.

### `SymmetryPhysics.Topology.GeometricBordism.unorientedBordismGroup_structure`
Source: [`SmoothBordismCore.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/SmoothBordismCore.lean#L550-L554)

```lean
theorem unorientedBordismGroup_structure (n : ℕ) (X : Type) [TopologicalSpace X] :
    (∀ x : UnorientedBordismGroup n X, x + x = 0) ∧
    (∀ (Y : Type) [TopologicalSpace Y] (f g : C(X, Y)),
      ContinuousMap.Homotopic f g →
      UnorientedBordismGroup.map n f = UnorientedBordismGroup.map n g)
```

### `SymmetryPhysics.Topology.GeometricBordism.point_ne_zero`
Source: [`ZeroDimBordismNonzero.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/ZeroDimBordismNonzero.lean#L23-L24)

```lean
theorem point_ne_zero :
    (UnorientedBordismGroupK.mk pointSingularManifold : UnorientedBordismGroup 0 PUnit) ≠ 0
```

### `SymmetryPhysics.Topology.GeometricBordism.SingularCohomology.mod2SingularCohomology_ring_functorial_homotopy_invariant`
Source: [`SingularCupProduct.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2Cohomology/SingularCupProduct.lean#L362-L369)

```lean
theorem mod2SingularCohomology_ring_functorial_homotopy_invariant
    (X Y : TopCat.{0}) (f g : X ⟶ Y) (H : TopCat.Homotopy f g) :
    (∀ (p q : ℕ) (x : (mod2SingularCohomology p).obj (op Y))
      (y : (mod2SingularCohomology q).obj (op Y)),
      (mod2SingularCohomology (p + q)).map f.op (cup x y) =
        cup ((mod2SingularCohomology p).map f.op x)
            ((mod2SingularCohomology q).map f.op y)) ∧
    (∀ n : ℕ, (mod2SingularCohomology n).map f.op = (mod2SingularCohomology n).map g.op)
```

### `SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI.steenrod_squares_axioms`
Source: [`SteenrodAxioms.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SteenrodAlgebra/SteenrodAxioms.lean#L68-L95)

```lean
theorem steenrod_squares_axioms :
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X n 0 x = x) ∧
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X n n x = SingularCohomology.cup x x) ∧
    (∀ (X : TopCat.{0}) {n k : ℕ}, n < k →
      ∀ (x : (mod2SingularCohomology n).obj (op X)), topSq X n k x = 0) ∧
    (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (n k : ℕ) (x : (mod2SingularCohomology n).obj (op Y)),
      ((mod2SingularCohomology (n + k)).map f.op) (topSq Y n k x) =
        topSq X n k (((mod2SingularCohomology n).map f.op) x)) ∧
    (∀ (X : TopCat.{0}) (p q k : ℕ)
      (x : (mod2SingularCohomology p).obj (op X))
      (y : (mod2SingularCohomology q).obj (op X)),
      topSq X (p + q) k (SingularCohomology.cup x y) =
        ∑ r : Fin (k + 1),
          SingularCohomology.cohomologyCast X (ZMod 2)
            (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
            (SingularCohomology.cup (topSq X p r.val x) (topSq X q (k - r.val) y))) ∧
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X (n + 1) 1 (topSq X n 1 x) = 0) ∧
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X (n + 2) 1 (topSq X n 2 x) =
        SingularCohomology.cohomologyCast X (ZMod 2) (by omega) (topSq X n 3 x)) ∧
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X (n + 2) 2 (topSq X n 2 x) =
        SingularCohomology.cohomologyCast X (ZMod 2) (by omega)
          (topSq X (n + 1) 3 (topSq X n 1 x))) ∧
    topSq (TopCat.of Bool) 0 0 boolIdemFalse ≠ 0
```

---

## Mod-2 Poincaré–Lefschetz Duality, Wu Classes, and Pontryagin's Theorem

Unconditional mod-2 Poincaré and Lefschetz duality on closed and bounded manifolds, Wu and Stiefel–Whitney classes, Wu's theorem for the tangent bundle, Pontryagin's bordism-invariance theorem, and non-bounding of `ℝℙ²`.

### `SymmetryPhysics.Topology.GeometricBordism.PoincareDuality.closedManifold_poincare_duality_mod2`
Source: [`ClosedManifoldPoincareDuality.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2DualityAndWu/ClosedManifoldPoincareDuality.lean#L513-L526)

```lean
theorem closedManifold_poincare_duality_mod2 (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    (∀ k : ℕ, Module.Finite (ZMod 2)
      ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M)))) ∧
    (∀ (k : ℕ) (_hk : k ≤ d), Nonempty
      ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M)) ≃ₗ[ZMod 2]
        Mod2Homology M (d - k))) ∧
    (∀ (k : ℕ) (hk : k ≤ d)
      (x : (SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M))),
      (∀ y : (SingularCohomology.mod2SingularCohomology (d - k)).obj (op (TopCat.of M)),
        singularKroneckerEval M d
          (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (Nat.add_sub_of_le hk)
            (SingularCohomology.cup x y))
          (manifoldFundamentalClass d M) = 0) → x = 0)
```

### `SymmetryPhysics.Topology.GeometricBordism.manifoldWithBoundary_lefschetz_duality_mod2`
Source: [`BoundaryManifoldLefschetzDuality.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2DualityAndWu/BoundaryManifoldLefschetzDuality.lean#L343-L361)

```lean
theorem manifoldWithBoundary_lefschetz_duality_mod2
    (d : ℕ) (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) (∞ : WithTop ℕ∞) W] :
    ∃ μW : topRelHomology W (boundarySet d W) (d + 1),
      Mod2CapProduct.boundaryConnect (topSSet W) (subspaceSubcomplex W (boundarySet d W)) d μW =
        boundaryFundamentalClass d W ∧
      (∀ k, Module.Finite (ZMod 2)
        ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of W)))) ∧
      (∀ k, Module.Finite (ZMod 2) (topRelCohomology W (boundarySet d W) k)) ∧
      (∀ (k : ℕ) (hk : k ≤ d + 1) (x : topCohomology W k),
        (∀ z : topRelCohomology W (boundarySet d W) (d + 1 - k),
          relKronecker (topSSet W) (subspaceSubcomplex W (boundarySet d W)) (d + 1)
            (SteenrodCupI.relCohomologyCast (topSSet W) (subspaceSubcomplex W (boundarySet d W))
              (Nat.add_sub_of_le hk)
              (cupRelRight (topSSet W) (subspaceSubcomplex W (boundarySet d W)) x z)) μW = 0) →
          x = 0) ∧
      PontryaginBordism.LefschetzRightNondeg (topSSet W)
        (subspaceSubcomplex W (boundarySet d W)) d μW
```

### `SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney.smoothPoincareSteenrodManifold`
Source: [`SmoothWuAndStiefelWhitney.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2DualityAndWu/SmoothWuAndStiefelWhitney.lean#L260-L262)

```lean
def smoothPoincareSteenrodManifold (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    PoincareSteenrodManifold d
```

### `SymmetryPhysics.Topology.GeometricBordism.pontryagin_sw_numbers_vanish_of_nullbordant`
Source: [`PontryaginBordismInvariance.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2DualityAndWu/PontryaginBordismInvariance.lean#L464-L469)

```lean
theorem pontryagin_sw_numbers_vanish_of_nullbordant
    (d : ℕ)
    (s : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 d))
    (hB : Nonempty (SmoothBordism s (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 d))))
    (I : List ℕ) (hI : I.sum = d) :
    swNumber d s.M I = 0
```

### `SymmetryPhysics.Topology.GeometricBordism.rp2_does_not_bound`
Source: [`RP2NonBounding.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2DualityAndWu/RP2NonBounding.lean#L71-L78)

```lean
theorem rp2_does_not_bound :
    swNumber 2 (RealProjManifold 2) [2] = 1 ∧
    IsEmpty (SmoothBordism (HausdorffSingularManifold.ofSingular (rpSingularManifold 2))
      (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 2))) ∧
    (UnorientedBordismGroupK.mk
      (HausdorffSingularManifold.ofSingular (rpSingularManifold 2)) :
      UnorientedBordismGroup 2 PUnit) ≠ 0 ∧
    Nontrivial (UnorientedBordismGroup 2 PUnit)
```

### `SymmetryPhysics.Topology.GeometricBordism.WuTheorem.wu_theorem_tangentBundle`
Source: [`WuTheoremTangentBundle.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2DualityAndWu/WuTheoremTangentBundle.lean#L484-L490)

```lean
theorem wu_theorem_tangentBundle
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) (∞ : WithTop ℕ∞) M] [BoundarylessManifold (𝓡 d) M] (n : ℕ) :
    PoincareDuality.topCohomologyEquivSingular M n
      (ThomCohomology.bundleSWClass d (TangentSpace (𝓡 d)) n) =
      SmoothWuAndStiefelWhitney.swClass d M n
```

---

## Sard's Theorem, Tubular Neighborhoods, Thom Spaces, and Pontryagin–Thom

Euclidean and manifold Sard theorems, regular-value submanifolds, tubular neighborhoods, Grassmannians, Thom spaces `MO(k, N)`, the unoriented Pontryagin–Thom isomorphism `𝔑ₙ ≅ π_{n+k}(MO(k, N))`, the mod-2 Thom isomorphism and `𝒜(1)`-module bridge, and smooth lens spaces.

### `SymmetryPhysics.Topology.GeometricBordism.Transversality.sard_criticalValues_measure_zero`
Source: [`SardTheorem.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/SardTheorem.lean#L280-L283)

```lean
theorem sard_criticalValues_measure_zero {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' criticalSetOn f U) = 0
```

### `SymmetryPhysics.Topology.GeometricBordism.Transversality.manifold_sard_criticalValues_measure_zero`
Source: [`ManifoldSard.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/ManifoldSard.lean#L90-L95)

```lean
theorem manifold_sard_criticalValues_measure_zero {m k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) :
    HasMeasureZeroInManifold k (f '' manifoldCriticalSet m k f)
```

### `SymmetryPhysics.Topology.GeometricBordism.Transversality.exists_regularValue_submanifold`
Source: [`ManifoldSard.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/ManifoldSard.lean#L199-L205)

```lean
theorem exists_regularValue_submanifold {m k : ℕ} (hkm : k ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N] [Nonempty N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) :
    ∃ (y : N) (hreg : IsManifoldRegularValue m k f y),
      letI
```

### `SymmetryPhysics.Topology.GeometricBordism.Tubular.compactSubmanifold_tubularNeighborhood`
Source: [`TubularNeighborhood.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/TubularNeighborhood.lean#L534-L539)

```lean
theorem compactSubmanifold_tubularNeighborhood {n N : ℕ} (hnN : n ≤ N) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [CompactSpace M] [T2Space M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x)) (he_inj : Injective e) :
    Nonempty (TubularNeighborhood hnN he himm)
```

### `SymmetryPhysics.Topology.GeometricBordism.Thom.thomSpace_suspension_and_rp_identities`
Source: [`ThomNormEquiv.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/ThomNormEquiv.lean#L360-L370)

```lean
theorem thomSpace_suspension_and_rp_identities
    {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    Nonempty (ThomSpace (WithLp 2 (F × ℝ)) (fun b => WithLp 2 (E b × Bundle.Trivial B ℝ b)) ≃ₜ
      ReducedSuspension (ThomSpace F E) (thomBasepoint F E)) ∧
    (∀ n : ℕ, Nonempty (ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) ≃ₜ
      RealProjManifold (n + 1))) ∧
    (∀ n : ℕ, Nonempty (MO 1 (n + 1) ≃ₜ RealProjManifold (n + 1)))
```

### `SymmetryPhysics.Topology.GeometricBordism.PontryaginThom.pontryaginThomMap_bordism_invariant`
Source: [`PontryaginThomMap.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/PontryaginThomMap.lean#L286-L290)

```lean
theorem pontryaginThomMap_bordism_invariant
    (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (s t : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 n))
    (hB : Nonempty (SmoothBordism s t)) :
    pontryaginThomClass n k N hk hN s = pontryaginThomClass n k N hk hN t
```

### `SymmetryPhysics.Topology.GeometricBordism.PontryaginThom.pontryaginThom_isomorphism`
Source: [`PontryaginThomIsomorphism.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/PontryaginThomIsomorphism.lean#L135-L136)

```lean
theorem pontryaginThom_isomorphism (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N) :
    Function.Bijective (pontryaginThomHom n k N hk hN)
```

### `SymmetryPhysics.Topology.GeometricBordism.ThomCohomology.thomSpaceRelCohomologyEquiv`
Source: [`ThomSpaceCohomology.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/ThomSpaceCohomology.lean#L507-L518)

```lean
def thomSpaceRelCohomologyEquiv
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (m : ℕ) :
    topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E)
      {thomBasepoint (EuclideanSpace ℝ (Fin r)) E} m ≃ₗ[ZMod 2]
    topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
      (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) m
```

### `SymmetryPhysics.Topology.GeometricBordism.ThomCohomology.bundleSWClass`
Source: [`BundleStiefelWhitney.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/BundleStiefelWhitney.lean#L48-L52)

```lean
def bundleSWClass (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (i : ℕ) : topCohomology B i
```

### `SymmetryPhysics.Topology.GeometricBordism.ThomCohomology.bundleSWClass_whitney_product`
Source: [`BundleStiefelWhitney.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/BundleStiefelWhitney.lean#L284-L302)

```lean
theorem bundleSWClass_whitney_product {r₁ r₂ : ℕ}
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁)) E₁)]
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r₁)) E₁] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r₁)) E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₂)) E₂)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r₂)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r₂)) E₂]
    (E₃ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r₁ + r₂))) E₃)]
    [∀ b, TopologicalSpace (E₃ b)] [∀ b, AddCommGroup (E₃ b)] [∀ b, Module ℝ (E₃ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin (r₁ + r₂))) E₃] [VectorBundle ℝ (EuclideanSpace ℝ (Fin (r₁ + r₂))) E₃]
    (φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r₁ + r₂))) E₃,
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂)) (fun b => E₁ b × E₂ b)))
    (hproj : ∀ p, (φ p).1 = p.1)
    (hfib : ∀ b : B, ∃ e : E₃ b ≃ₜ E₁ b × E₂ b,
      (∀ v, φ (Bundle.TotalSpace.mk' _ b v) = Bundle.TotalSpace.mk' _ b (e v)) ∧ (∀ v, v ≠ 0 ↔ e v ≠ 0))
    (n : ℕ) :
    bundleSWClass (r₁ + r₂) E₃ n =
      ∑ i : Fin (n + 1), topCohomologyCast (by have := i.isLt; omega : i.val + (n - i.val) = n)
        (cup (topSSet B) (bundleSWClass r₁ E₁ i.val) (bundleSWClass r₂ E₂ (n - i.val)))
```

### `SymmetryPhysics.Topology.GeometricBordism.ThomCohomology.thomIsomorphism_and_a1_module_bridge`
Source: [`ThomAlgebraBridge.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SardAndPontryaginThom/ThomAlgebraBridge.lean#L461-L483)

```lean
theorem thomIsomorphism_and_a1_module_bridge
    (B : Type) [TopologicalSpace B] [CompactSpace B]
    (r : ℕ) (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (k N : ℕ) :
    (∃! U : topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
        (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) r,
      ∀ b : B, fiberRestrict E b U ≠ 0) ∧
    (∀ (U : topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
        (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) r),
      (∀ b : B, fiberRestrict E b U ≠ 0) →
      ∀ m : ℕ, Function.Bijective (thomCupMap (EuclideanSpace ℝ (Fin r)) E m U)) ∧
    (∀ m : ℕ, Nonempty (topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin r)) E} m ≃ₗ[ZMod 2]
      topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
        (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) m)) ∧
    Nonempty (ShiftedTruncatedA1Iso k N
      (reducedMod2Cohomology (ThomSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N))
        (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N)))
      (ThomRPA1Modules.thomRPMod (k : ℤ)))
```

### `SymmetryPhysics.Topology.GeometricBordism.Generators.smoothLensSpace_manifold_and_specializations`
Source: [`SmoothLensSpaces.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Manifolds/SmoothLensSpaces.lean#L446-L454)

```lean
theorem smoothLensSpace_manifold_and_specializations
    (d m : ℕ) (_hd : 1 ≤ d) (_hm : 1 ≤ m) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    CompactSpace (SmoothLensSpace d m w hw) ∧
    T2Space (SmoothLensSpace d m w hw) ∧
    IsManifold (𝓡 (2 * d - 1)) (∞ : WithTop ℕ∞) (SmoothLensSpace d m w hw) ∧
    BoundarylessManifold (𝓡 (2 * d - 1)) (SmoothLensSpace d m w hw) ∧
    IsLocalDiffeomorph (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1)) (∞ : WithTop ℕ∞)
      (lensProj d m w hw)
```

---

## Collars, Thom's Unoriented Bordism Ring, and Relative Bordism

Smooth boundary collar theorem and equivalence of collared and uncollared bordism, the graded ring `𝔑_*`, classification of compact 1-manifolds (`𝔑₁ = 0`), Thom's 1954 theorem `𝔑_* ≃ₐ 𝔽₂[xᵢ : i ≠ 2ʲ − 1]`, and the pair long exact sequence and excision for relative bordism.

### `SymmetryPhysics.Topology.GeometricBordism.exists_boundaryCollar_of_compact`
Source: [`SmoothCollarTheorem.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Manifolds/SmoothCollarTheorem.lean#L345-L347)

```lean
theorem exists_boundaryCollar_of_compact [T2Space W] [CompactSpace W] :
    ∃ c : BoundaryCollar (𝓡 d) ∞ (((𝓡 d).prod (𝓡∂ 1)).boundary W) W,
      ∀ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W, c.bdy q = q.1
```

### `SymmetryPhysics.Topology.GeometricBordism.uncollaredBordism_equiv_collared`
Source: [`UncollaredBordismEquiv.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/UncollaredBordismEquiv.lean#L300-L301)

```lean
theorem uncollaredBordism_equiv_collared (n : ℕ) (X : Type) [TopologicalSpace X] :
    Nonempty (UncollaredBordismGroup n X ≃+ UnorientedBordismGroup n X)
```

### `SymmetryPhysics.Topology.GeometricBordism.unorientedBordismRing_nontrivial_char2`
Source: [`UnorientedBordismRing.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/UnorientedBordismRing.lean#L353-L358)

```lean
theorem unorientedBordismRing_nontrivial_char2 :
    Nontrivial UnorientedBordismRing ∧
    (∀ x : UnorientedBordismRing, x + x = 0) ∧
    (1 : UnorientedBordismRing) =
      DirectSum.of (fun n => UnorientedBordismGroup n PUnit) 0
        (UnorientedBordismGroupK.mk pointSingularManifold)
```

### `SymmetryPhysics.Topology.GeometricBordism.compact_closed_oneManifold_diffeo_fin_spheres`
Source: [`CompactOneManifoldClassification.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Manifolds/CompactOneManifoldClassification.lean#L375-L379)

```lean
theorem compact_closed_oneManifold_diffeo_fin_spheres
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) (∞ : WithTop ℕ∞) M] [BoundarylessManifold (𝓡 1) M] :
    ∃ m : ℕ, Nonempty (Diffeomorph (𝓡 1) (𝓡 1) M (Fin m × SmoothSphere 1) (∞ : WithTop ℕ∞))
```

### `SymmetryPhysics.Topology.GeometricBordism.unorientedBordismGroup_one_eq_zero`
Source: [`CompactOneManifoldClassification.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Manifolds/CompactOneManifoldClassification.lean#L482-L483)

```lean
theorem unorientedBordismGroup_one_eq_zero :
    Subsingleton (UnorientedBordismGroup 1 PUnit)
```

### `SymmetryPhysics.Topology.GeometricBordism.ThomGenerators.thomGeneratorRingHom_injective`
Source: [`ThomGeneratorIndependence.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/ThomGeneratorIndependence.lean#L318-L318)

```lean
theorem thomGeneratorRingHom_injective : Function.Injective thomGeneratorRingHom
```

### `SymmetryPhysics.Topology.GeometricBordism.thom_sw_numbers_determine_bordism`
Source: [`ThomUnorientedRing.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/ThomUnorientedRing.lean#L137-L139)

```lean
theorem thom_sw_numbers_determine_bordism (n : ℕ) (x : UnorientedBordismGroup n PUnit.{1})
    (h : ∀ (I : List ℕ) (hI : I.sum = n), swNumberHom n I hI x = 0) :
    x = 0
```

### `SymmetryPhysics.Topology.GeometricBordism.thomGeneratorRingHom_bijective`
Source: [`ThomUnorientedRing.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/ThomUnorientedRing.lean#L444-L444)

```lean
theorem thomGeneratorRingHom_bijective : Function.Bijective thomGeneratorRingHom
```

### `SymmetryPhysics.Topology.GeometricBordism.bordism_pair_les_exact`
Source: [`BordismExactSequence.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/BordismExactSequence.lean#L439-L443)

```lean
theorem bordism_pair_les_exact :
    Set.range (bordismInclMap n X A) = (bordismQuotMap n X A).ker ∧
    Set.range (bordismQuotMap (n + 1) X A) = (bordismBoundaryMap n X A).ker ∧
    Set.range (bordismBoundaryMap n X A) = (bordismInclMap n X A).ker ∧
    Function.Surjective (bordismQuotMap 0 X A)
```

### `SymmetryPhysics.Topology.GeometricBordism.bordism_excision_bijective`
Source: [`BordismExcision.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/UnorientedBordism/BordismExcision.lean#L397-L398)

```lean
theorem bordism_excision_bijective (n : ℕ) {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A) : Function.Bijective (bordismExcisionMap n X A U)
```

---

## Tangential Structures, General `θ`-Bordism, and 1D Spin Bordism

Unified `TangentialStructure` covering `O, SO, Spin, Spinᶜ, Pin⁺, Pin⁻`, embedded codimension-`k` `θ`-bordism groups `Ωₙ^θ(X)` and generalized Pontryagin–Thom for every `SO(N)`-equivariant structure, and intrinsic `Ω₁^{Spin}(pt) ≅ ℤ₂`.

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.surjective_pinToOrthogonal`
Source: [`CliffordPinSurjectivity.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/CliffordPinSurjectivity.lean#L88-L89)

```lean
theorem surjective_pinToOrthogonal (b : Bool) (k : ℕ) :
    Function.Surjective (pinToOrthogonal b k)
```

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.surjective_spinToSO`
Source: [`CliffordPinSurjectivity.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/CliffordPinSurjectivity.lean#L178-L178)

```lean
theorem surjective_spinToSO (k : ℕ) : Function.Surjective (spinToSO k)
```

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.surjective_spincToSO`
Source: [`CliffordPinSurjectivity.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/CliffordPinSurjectivity.lean#L188-L188)

```lean
theorem surjective_spincToSO (k : ℕ) : Function.Surjective (spincToSO k)
```

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.unorientedStructure`
Source: [`TangentialStructure.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/TangentialStructure.lean#L469-L469)

```lean
def unorientedStructure (k N : ℕ) : TangentialStructure k N
```

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.orientedStructure`
Source: [`TangentialStructure.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/TangentialStructure.lean#L521-L521)

```lean
def orientedStructure (k N : ℕ) : TangentialStructure k N
```

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.spinStructure`
Source: [`ClassicalTangentialStructures.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ClassicalTangentialStructures.lean#L407-L407)

```lean
def spinStructure (k N m : ℕ) : TangentialStructure k N
```

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.spincStructure`
Source: [`ClassicalTangentialStructures.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ClassicalTangentialStructures.lean#L412-L412)

```lean
def spincStructure (k N m : ℕ) : TangentialStructure k N
```

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.tangentialPinPlusStructure`
Source: [`ClassicalTangentialStructures.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ClassicalTangentialStructures.lean#L429-L429)

```lean
abbrev tangentialPinPlusStructure (k N m : ℕ) : TangentialStructure k N
```

### `SymmetryPhysics.Topology.GeometricBordism.Tangential.tangentialPinMinusStructure`
Source: [`ClassicalTangentialStructures.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ClassicalTangentialStructures.lean#L433-L433)

```lean
abbrev tangentialPinMinusStructure (k N m : ℕ) : TangentialStructure k N
```

### `SymmetryPhysics.Topology.GeometricBordism.Theta.ThetaBordismGroup.map`
Source: [`ThetaBordismGroup.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ThetaBordismGroup.lean#L164-L165)

```lean
def map (φ : C(X, Y)) :
    ThetaBordismGroup n k N h2 hN2 θ X →+ ThetaBordismGroup n k N h2 hN2 θ Y
```

### `SymmetryPhysics.Topology.GeometricBordism.Theta.ThetaBordismGroup.changeStructure`
Source: [`ThetaBordismGroup.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ThetaBordismGroup.lean#L279-L282)

```lean
def changeStructure {θ₁ θ₂ : TangentialStructure k N}
    [SOEquivariantStructure θ₁] [SOEquivariantStructure θ₂]
    (g : TangentialHom θ₁ θ₂) :
    ThetaBordismGroup n k N h2 hN2 θ₁ X →+ ThetaBordismGroup n k N h2 hN2 θ₂ X
```

### `SymmetryPhysics.Topology.GeometricBordism.Theta.ThetaBordismGroup.map_eq_of_homotopic`
Source: [`ThetaBordismGroup.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ThetaBordismGroup.lean#L222-L223)

```lean
theorem map_eq_of_homotopic {φ ψ : C(X, Y)} (h : ContinuousMap.Homotopic φ ψ) :
    map (n := n) (k := k) (N := N) (h2 := h2) (hN2 := hN2) (θ := θ) φ = map ψ
```

### `SymmetryPhysics.Topology.GeometricBordism.Theta.thetaBordismToUnorientedHom_bijective`
Source: [`ThetaBordismUnoriented.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ThetaBordismUnoriented.lean#L415-L418)

```lean
theorem thetaBordismToUnorientedHom_bijective {n k N : ℕ} (hnk : n + 1 < k)
    (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N) :
    Function.Bijective (thetaBordismToUnorientedHom (n := n) (k := k) (N := N) h2 hN2
      (θ := unorientedStructure k N) (X := PUnit))
```

### `SymmetryPhysics.Topology.GeometricBordism.Theta.thetaPontryaginThom_isomorphism`
Source: [`ThetaPontryaginThomIsomorphism.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/TangentialBordism/ThetaPontryaginThomIsomorphism.lean#L355-L357)

```lean
theorem thetaPontryaginThom_isomorphism (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X] :
    Function.Bijective (thetaPontryaginThomHom n k N h2 hN2 θ X)
```

### `SymmetryPhysics.Topology.GeometricBordism.omegaSpin1_iso_zmod2`
Source: [`SpinBordismOneIso.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SpinBordism1D/SpinBordismOneIso.lean#L572-L575)

```lean
theorem omegaSpin1_iso_zmod2 :
    Function.Bijective spinBordism1ParityHom ∧
    spinBordism1Class SpinManifold1.boundingSpinCircleManifold = 0 ∧
    spinBordism1Class SpinManifold1.lieSpinCircleManifold ≠ 0
```

### `SymmetryPhysics.Topology.GeometricBordism.Theta.spinBordism1ToThetaHom_bijective`
Source: [`SpinBordism1ToTheta.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SpinBordism1D/SpinBordism1ToTheta.lean#L538-L539)

```lean
theorem spinBordism1ToThetaHom_bijective (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    Function.Bijective (spinBordism1ToThetaHom k N m hk hN hm)
```

---

## Steenrod Algebra, Eilenberg–MacLane Spaces, and the Mod-2 Adams Spectral Sequence

Exact-couple spectral sequences, the full mod-2 Steenrod algebra `𝒜`, Milnor dual Hopf pairing, resolution-independent `Ext`, topological Adem relations, Eilenberg–MacLane representability, stable Pontryagin–Thom, `H^*(MSpin; 𝔽₂) ≅ 𝒜 ⊗_{𝒜(1)} 𝔽₂` below degree `8`, and convergence of the mod-2 Adams spectral sequence.

### `SymmetryPhysics.Topology.GeometricBordism.ExactCouple.BigradedExactCouple.pageE_succ_equiv_cohomology`
Source: [`ExactCoupleCore.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SpectralSequencesAndAdams/ExactCoupleCore.lean#L349-L357)

```lean
def pageE_succ_equiv_cohomology :
    (r : ℕ) → (hr : 1 ≤ r) → (s t : ℤ) →
      C.pageE (r + 1) s t ≃ₗ[R]
        LinearMap.ker (C.pageDiff r hr s t) ⧸
          Submodule.comap (LinearMap.ker (C.pageDiff r hr s t)).subtype
            (LinearMap.range (C.pageDiffIn r hr s t))
  | 0, hr, _, _ => absurd hr (by omega)
  | m + 1, hr, s, t => by
    have hker : (C.page (m + 1)).derivedZ s t = LinearMap.ker (C.pageDiff (m + 1) hr s t)
```

### `SymmetryPhysics.Topology.GeometricBordism.TowerConvergence.strong_convergence_filtration_equiv_EInfty`
Source: [`TowerConvergence.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SpectralSequencesAndAdams/TowerConvergence.lean#L397-L401)

```lean
def strong_convergence_filtration_equiv_EInfty (C : BigradedExactCouple.{u, v} R 0)
    (hHP : IsHalfPlane C) (n : ℤ) (s : ℕ)
    (hlim : Subsingleton (stemTower C (s + 1) (n + s)).lim)
    (hfin : ∀ u v, Finite (C.pageE 2 u v)) :
    filtrationGraded C n s ≃ₗ[R] pageEInfty C s (n + s)
```

### `SymmetryPhysics.Topology.GeometricBordism.TowerConvergence.pageEInfty_equiv_pageE_of_finite_E2`
Source: [`TowerConvergence.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SpectralSequencesAndAdams/TowerConvergence.lean#L410-L412)

```lean
theorem pageEInfty_equiv_pageE_of_finite_E2 (C : BigradedExactCouple.{u, v} R 0)
    (hHP : IsHalfPlane C) (s : ℕ) (t : ℤ) (hfin : Finite (C.pageE 2 s t)) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ≥ r₀, Nonempty (pageEInfty C s t ≃ₗ[R] C.pageE r s t)
```

### `SymmetryPhysics.Topology.GeometricBordism.steenrodAlgebra_adem_relation`
Source: [`SteenrodAlgebraCore.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SteenrodAlgebra/SteenrodAlgebraCore.lean#L63-L66)

```lean
theorem steenrodAlgebra_adem_relation (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
    sqGen a * sqGen b =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (sqGen (a + b - c) * sqGen c)
```

### `SymmetryPhysics.Topology.GeometricBordism.admissibleMonomials_linearIndependent`
Source: [`SteenrodAdmissibleBasis.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SteenrodAlgebra/SteenrodAdmissibleBasis.lean#L229-L230)

```lean
theorem admissibleMonomials_linearIndependent :
    LinearIndependent (ZMod 2) (fun I : AdmissibleSeq => sqMonomial I.1)
```

### `SymmetryPhysics.Topology.GeometricBordism.milnorDual_hopf_pairing`
Source: [`MilnorDualPairing.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SteenrodAlgebra/MilnorDualPairing.lean#L304-L307)

```lean
theorem milnorDual_hopf_pairing (d : ℕ) :
    Function.Bijective (milnorPairingMap d) ∧
    (∀ (a b : SteenrodAlgebra) (x : MilnorDualSteenrod),
      milnorPairing (a * b) x = milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (milnorCoprod x))
```

### `SymmetryPhysics.Topology.GeometricBordism.changeOfRingsHomEquiv`
Source: [`SteenrodChangeOfRings.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SteenrodAlgebra/SteenrodChangeOfRings.lean#L215-L216)

```lean
noncomputable def changeOfRingsHomEquiv (M : GradedA1Module) (N : GradedAModule) :
    AHom (induceA1ToA M) N ≃ₗ[ZMod 2] A1Hom M (restrictAToA1 N)
```

### `SymmetryPhysics.Topology.GeometricBordism.topological_steenrod_adem_relation`
Source: [`TopologicalAdemRelations.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SteenrodAlgebra/TopologicalAdemRelations.lean#L66-L71)

```lean
theorem topological_steenrod_adem_relation (X : TopCat.{0}) (a b : ℕ) (ha : 0 < a)
    (hab : a < 2 * b) (x : Mod2CohomologyRing X) :
    ringSq X a (ringSq X b x) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
          ringSq X (a + b - c) (ringSq X c x)
```

### `SymmetryPhysics.Topology.GeometricBordism.SimplicialEM.simplicialK_representability`
Source: [`SimplicialEilenbergMacLane.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/HomotopyAndSpectra/SimplicialEilenbergMacLane.lean#L424-L425)

```lean
def simplicialK_representability (S : SSet.{0}) (n : ℕ) :
    SimplicialHomotopyClasses S (simplicialEM (ZMod 2) n) ≃ Mod2CapProduct.Cohomology S n
```

### `SymmetryPhysics.Topology.GeometricBordism.StableHomotopy.stablePontryaginThomHom_bijective`
Source: [`StableHomotopyGroups.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/HomotopyAndSpectra/StableHomotopyGroups.lean#L577-L577)

```lean
theorem stablePontryaginThomHom_bijective (n : ℕ) : Function.Bijective (stablePontryaginThomHom n)
```

### `SymmetryPhysics.Topology.GeometricBordism.MSpinCohomology.mspin_cohomology_iso_induceA1_below_eight`
Source: [`MSpinCohomology.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/MSpinAndWittenSU2/MSpinCohomology.lean#L85-L94)

```lean
theorem mspin_cohomology_iso_induceA1_below_eight
    (k N m : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (_hm : 8 ≤ m) :
    (∀ t < 8, Function.Bijective (mspinA1InduceMap k N m t)) ∧
    (∀ p t, p + t < 8 → ∀ (a : steenrodDeg p) (x : (induceA1ToA trivialA1Module).carrier t),
      mspinA1InduceMap k N m (t + p) ((induceA1ToA trivialA1Module).actA p t a x) =
        relCohomologyCast (topSSet (Mθ (spinStructure k N m)))
          (subspaceSubcomplex (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)})
          (by omega : t + k + p = t + p + k)
          (topRelSteenrodAct (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)}
            p (t + k) a (mspinA1InduceMap k N m t x)))
```

### `SymmetryPhysics.Topology.GeometricBordism.AdamsSpectralSequence.adams_spectral_sequence_convergence`
Source: [`AdamsSpectralSequence.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/SpectralSequencesAndAdams/AdamsSpectralSequence.lean#L533-L536)

```lean
theorem adams_spectral_sequence_convergence
    (E : Spectrum) (hConn : IsConnectiveSpectrum E) (hFin : IsFiniteTypeSpectrum E) :
    ∃ (T : AdamsTower E),
      let C : BigradedExactCouple ℤ 0
```

---

## 5D Spin Bordism of `ℍℙⁿ` and the `SU(2)` Global Anomaly Bridge

Stable stem-5 homotopy `π₅^s((ℍℙⁿ)_+ ∧ MSpin) ≅ ℤ₂`, embedded codimension-`k` Spin bordism `Ω₅^{Spin}(ℍℙⁿ) ≅ ℤ₂` (`n ≥ 2`, with `ℍℙⁿ` standing in for `BSU(2)` through degree `4n + 3 ≥ 11`), and the direct bridge equating its order to the `SU(2)` entry of `SpinBordismAnomalies.spinBordism5`.

### `SymmetryPhysics.Topology.GeometricBordism.SpinBordismBSU2.pi5StableHPSmashMSpin_iso_zmod2`
Source: [`SpinBordismBSU2.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/MSpinAndWittenSU2/SpinBordismBSU2.lean#L181-L182)

```lean
theorem pi5StableHPSmashMSpin_iso_zmod2 (n : ℕ) (hn : 1 ≤ n) :
    Bijective (wittenStableHom n hn)
```

### `SymmetryPhysics.Topology.GeometricBordism.SpinBordismBSU2.omega5_spin_bsu2_iso_zmod2`
Source: [`SpinBordismBSU2.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/MSpinAndWittenSU2/SpinBordismBSU2.lean#L262-L264)

```lean
theorem omega5_spin_bsu2_iso_zmod2
    (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n) :
    Function.Bijective (omega5SpinBSU2Hom k N m n hk hN hm hn)
```

### `SymmetryPhysics.Topology.GeometricBordism.SU2GeometricAnomalyBridge.omega5_spin_hp_card_eq_spinBordism5_su2`
Source: [`SU2GeometricAnomalyBridge.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/MSpinAndWittenSU2/SU2GeometricAnomalyBridge.lean#L74-L88)

```lean
theorem omega5_spin_hp_card_eq_spinBordism5_su2
    (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n) :
    Nat.card
      (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
        (QuatProjManifold n)) =
      (spinBordism5 (.simple SimpleLieType.su2)).order ∧
    Nat.card
      (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
        (QuatProjManifold n)) =
      derivedBordism5Order (.simple SimpleLieType.su2) ∧
    Nat.card
      (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
        (QuatProjManifold n)) =
      2 ^ (∑ s ∈ Finset.range 5,
        Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu2Res.ext s (s + 5)))
```

### `SymmetryPhysics.Topology.GeometricBordism.SU2GeometricAnomalyBridge.su2_witten_five_way_agreement`
Source: [`SU2GeometricAnomalyBridge.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/MSpinAndWittenSU2/SU2GeometricAnomalyBridge.lean#L107-L131)

```lean
theorem su2_witten_five_way_agreement :
    (derivedBordism5Order (.simple SimpleLieType.su2) = 2 ∧
      ¬ HasLongRootA2 SimpleLieType.su2 ∧
      (classifyingHMod2 SimpleLieType.su2).sq2_x4 = 0) ∧
    (2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu2Res.ext s (s + 5))) = 2 ∧
      2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bu1Res.ext s (s + 5))) = 1 ∧
      2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu3Res.ext s (s + 5))) = 1 ∧
      2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bu2Res.ext s (s + 5))) = 1) ∧
    (Fintype.card (ABSCliffordKOTheory.bottPiSp 4) = 2 ∧
      Subsingleton (ABSCliffordKOTheory.bottPiU 4)) ∧
    (WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 0) = 1 ∧
      WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 1) = -1 ∧
      WittenSU2SpectralFlow.spectralFlowCount
        (WittenSU2SpectralFlow.wittenMultiDoubletSpectralPath 1) = 1 ∧
      ∀ N_f : ℕ,
        (∏ _ : Fin N_f,
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 1) /
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 0)) = 1 ↔
          Even N_f) ∧
    (∀ (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n),
      Function.Bijective (omega5SpinBSU2Hom k N m n hk hN hm hn) ∧
      Nat.card
        (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
          (QuatProjManifold n)) =
        (spinBordism5 (.simple SimpleLieType.su2)).order)
```

---

## Cohomology of Standard Spaces and Integral Characteristic Classes

Mod-2 cohomology rings of `ℂℙⁿ`, `ℍℙⁿ`, and real Grassmannians, integral Thom isomorphism for oriented vector bundles, and Euler, Chern, and Pontryagin classes.

### `SymmetryPhysics.Topology.GeometricBordism.ComplexProj.complexProj_mod2Cohomology_ring`
Source: [`ComplexProjCohomology.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2Cohomology/ComplexProjCohomology.lean#L577-L581)

```lean
theorem complexProj_mod2Cohomology_ring (n : ℕ) :
    (∀ t, t ≤ n → Nonempty (topCohomology (ComplexProjManifold n) (2 * t) ≃ₗ[ZMod 2] ZMod 2) ∧ cpGenPow n t ≠ 0) ∧
    (∀ m, (Odd m ∨ 2 * n < m) → Subsingleton (topCohomology (ComplexProjManifold n) m)) ∧
    ssetSq (topSSet (ComplexProjManifold n)) 2 2 (cpGen n) = cup (topSSet (ComplexProjManifold n)) (cpGen n) (cpGen n) ∧
    ssetSq (topSSet (ComplexProjManifold n)) 2 1 (cpGen n) = 0
```

### `SymmetryPhysics.Topology.GeometricBordism.QuatProj.quatProj_mod2Cohomology_ring`
Source: [`QuatProjCohomology.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2Cohomology/QuatProjCohomology.lean#L346-L352)

```lean
theorem quatProj_mod2Cohomology_ring (n : ℕ) :
    (∀ t, t ≤ n → Nonempty (topCohomology (QuatProjManifold n) (4 * t) ≃ₗ[ZMod 2] ZMod 2) ∧ hpGenPow n t ≠ 0) ∧
    (∀ m, (m % 4 ≠ 0 ∨ 4 * n < m) → Subsingleton (topCohomology (QuatProjManifold n) m)) ∧
    ssetSq (topSSet (QuatProjManifold n)) 4 4 (hpGen n) = cup (topSSet (QuatProjManifold n)) (hpGen n) (hpGen n) ∧
    ssetSq (topSSet (QuatProjManifold n)) 4 1 (hpGen n) = 0 ∧
    ssetSq (topSSet (QuatProjManifold n)) 4 2 (hpGen n) = 0 ∧
    ssetSq (topSSet (QuatProjManifold n)) 4 3 (hpGen n) = 0
```

### `SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology.grassmannian_sw_classes_algIndependent`
Source: [`GrassmannianCohomology.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/Mod2Cohomology/GrassmannianCohomology.lean#L509-L513)

```lean
theorem grassmannian_sw_classes_algIndependent (k M : ℕ)
    (P Q : MvPolynomial (Fin k) (ZMod 2))
    (hP : ∀ m ∈ P.support, swWeightedDeg m ≤ M)
    (hQ : ∀ m ∈ Q.support, swWeightedDeg m ≤ M)
    (heq : swPolynomialMap k M P = swPolynomialMap k M Q) : P = Q
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.intThomClass_existsUnique`
Source: [`IntegralThomIsomorphism.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/IntegralThomIsomorphism.lean#L104-L110)

```lean
theorem intThomClass_existsUnique {r : ℕ} {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) :
    ∃! U : IntTopRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) r,
      ∀ b : B, intFiberRestrict E b U = O.ori b
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.intThomCupMap_bijective_gen`
Source: [`IntegralThomIsomorphism.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/IntegralThomIsomorphism.lean#L72-L74)

```lean
theorem intThomCupMap_bijective_gen {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) (m : ℕ) :
    Function.Bijective (intThomCupMap F E m (intThomClassGen O))
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.eulerClassGen_prod`
Source: [`IntegralThomIsomorphism.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/IntegralThomIsomorphism.lean#L372-L380)

```lean
theorem eulerClassGen_prod {B : Type} [TopologicalSpace B] [CompactSpace B]
    {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₁ : B → Type} [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    {E₂ : B → Type} [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r₁ r₂ : ℕ} {eF₁ : F₁ ≃ₜ (Fin r₁ → ℝ)} {h0₁ : ∀ v, v ≠ 0 ↔ eF₁ v ≠ 0} (O₁ : BundleOrientation E₁ eF₁ h0₁)
    {eF₂ : F₂ ≃ₜ (Fin r₂ → ℝ)} {h0₂ : ∀ v, v ≠ 0 ↔ eF₂ v ≠ 0} (O₂ : BundleOrientation E₂ eF₂ h0₂) :
    eulerClassGen (O₁.prod O₂) = intCup (topSSet B) (eulerClassGen O₁) (eulerClassGen O₂)
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.chernClassGen_whitney_sum`
Source: [`ChernAxioms.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/ChernAxioms.lean#L428-L439)

```lean
theorem chernClassGen_whitney_sum {B F₁ F₂ : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace ℝ F₁] [IsScalarTower ℝ ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedSpace ℝ F₂] [IsScalarTower ℝ ℂ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)] [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)] [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r₁ r₂ : ℕ} (eF₁ : F₁ ≃L[ℂ] (Fin r₁ → ℂ)) (eF₂ : F₂ ≃L[ℂ] (Fin r₂ → ℂ))
    (eF₁₂ : (F₁ × F₂) ≃L[ℂ] (Fin (r₁ + r₂) → ℂ)) (k : ℕ) :
    chernClassGen (F := F₁ × F₂) (E₁ ×ᵇ E₂) eF₁₂ k = chernSeqMul (chernClassGen E₁ eF₁) (chernClassGen E₂ eF₂) k
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.chernClass_top`
Source: [`ChernTopEuler.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/ChernTopEuler.lean#L331-L338)

```lean
theorem chernClass_top {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ}
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℂ (Fin r)) E] :
    chernClass (r := r) E r = complexEulerClass (r := r) E
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.pontryaginClassGen_whitney_sum_two_torsion`
Source: [`ChernPontryaginClasses.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/ChernPontryaginClasses.lean#L328-L338)

```lean
theorem pontryaginClassGen_whitney_sum_two_torsion {B F₁ F₂ : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r₁ r₂ : ℕ} (eF₁ : F₁ ≃L[ℝ] (Fin r₁ → ℝ)) (eF₂ : F₂ ≃L[ℝ] (Fin r₂ → ℝ))
    (eF₁₂ : (F₁ × F₂) ≃L[ℝ] (Fin (r₁ + r₂) → ℝ)) (n : ℕ) :
    (2 : ℤ) • (pontryaginClassGen (F := F₁ × F₂) (E₁ ×ᵇ E₂) eF₁₂ n -
      ∑ i : Fin (n + 1), intCohomologyCast (topSSet B) (by omega : 4 * i.1 + 4 * (n - i.1) = 4 * n)
        (intCup (topSSet B) (pontryaginClassGen E₁ eF₁ i.1) (pontryaginClassGen E₂ eF₂ (n - i.1)))) = 0
```

---

## Integral Poincaré Duality, de Rham–Stokes, and the 4D Hirzebruch Signature Theorem

Integral Poincaré duality, intersection forms and signature (`σ(ℂℙ²) = +1`), exterior derivatives, Stokes' theorem, de Rham's theorem, smooth orthogonal connections, and both the topological (`3σ(M) = ⟨p₁(TM), [M]_ℤ⟩`) and Chern–Weil (`σ(M) = (1/3) ∫_M p₁(R_∇)`) 4D Hirzebruch signature theorems.

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.orientedManifold_integral_poincare_duality`
Source: [`IntegralPoincareDuality.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/IntegralPoincareDuality.lean#L433-L437)

```lean
theorem orientedManifold_integral_poincare_duality
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) :
    (∀ (k : ℕ) (hk : k ≤ d), Function.Bijective (intPoincareDualityMap d M O k hk)) ∧
    (∀ k : ℕ, d < k → Subsingleton (IntTopCohomology M k))
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.realIntersectionForm_symm_nondegenerate`
Source: [`RealIntersectionForm.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/RealIntersectionForm.lean#L298-L302)

```lean
theorem realIntersectionForm_symm_nondegenerate
    (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M) :
    (∀ x y, realIntersectionForm k M O x y = realIntersectionForm k M O y x) ∧
    (∀ x, (∀ y, realIntersectionForm k M O x y = 0) → x = 0)
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.manifoldSignature_reverse`
Source: [`ManifoldSignature.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/ManifoldSignature.lean#L58-L61)

```lean
theorem manifoldSignature_reverse
    (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M) :
    manifoldSignature k M O.reverse = -manifoldSignature k M O
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.manifoldSignature_cp2_abs_eq_one`
Source: [`ManifoldSignature.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/ManifoldSignature.lean#L277-L279)

```lean
theorem manifoldSignature_cp2_abs_eq_one
    (O : IntManifoldOrientation 4 (ComplexProjManifold 2)) :
    |manifoldSignature 1 (ComplexProjManifold 2) O| = 1
```

### `SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology.manifoldSignature_cp2_eq_one`
Source: [`CP2SignatureSign.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/IntegralCohomologyAndClasses/CP2SignatureSign.lean#L291-L292)

```lean
theorem manifoldSignature_cp2_eq_one :
    manifoldSignature 1 (ComplexProjManifold 2) (complexProjIntOrientation 2) = 1
```

### `SymmetryPhysics.Topology.GeometricBordism.exteriorDerivative_axioms`
Source: [`ExteriorDerivative.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/DeRhamAndChernWeil/ExteriorDerivative.lean#L433-L440)

```lean
theorem exteriorDerivative_axioms :
    (∀ (k : ℕ) (η : DiffForm I M k), extDeriv (extDeriv η) = 0) ∧
    (∀ (p q : ℕ) (α : DiffForm I M p) (β : DiffForm I M q),
      extDeriv (DiffForm.wedge α β) =
        DiffForm.castDegree (by omega : p + 1 + q = p + q + 1) (DiffForm.wedge (extDeriv α) β) +
        (-1 : ℝ) ^ p • DiffForm.wedge α (extDeriv β)) ∧
    (∀ (k : ℕ) (f : M → N) (hf : ContMDiff I J ∞ f) (η : DiffForm J N k),
      pullbackForm f hf (extDeriv η) = extDeriv (pullbackForm f hf η))
```

### `SymmetryPhysics.Topology.GeometricBordism.manifold_stokes_bundled`
Source: [`ManifoldStokes.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/DeRhamAndChernWeil/ManifoldStokes.lean#L447-L450)

```lean
theorem manifold_stokes_bundled {d : ℕ} (W : OrientedCompactManifoldWithBoundary d)
    (η : DiffForm ((𝓡 d).prod (𝓡∂ 1)) W.carrier d) :
    integralFormW W (extDeriv η) =
      integralFormClosed (boundaryOf W) (pullbackForm (boundaryIncl W) contMDiff_boundary_val η)
```

### `SymmetryPhysics.Topology.GeometricBordism.deRham_theorem`
Source: [`DeRhamTheorem.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/DeRhamAndChernWeil/DeRhamTheorem.lean#L369-L373)

```lean
theorem deRham_theorem
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] (k : ℕ) :
    Function.Bijective (deRhamIntegrationHom d M k)
```

### `SymmetryPhysics.Topology.GeometricBordism.intTensorRealToRealSingular_bijective`
Source: [`RealCohomologyUCTBridge.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/DeRhamAndChernWeil/RealCohomologyUCTBridge.lean#L562-L564)

```lean
theorem intTensorRealToRealSingular_bijective (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (k : ℕ) :
    Function.Bijective (intTensorRealToRealSingular M k)
```

### `SymmetryPhysics.Topology.GeometricBordism.exists_smoothOrthogonalConnection`
Source: [`SmoothConnectionExistence.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/DeRhamAndChernWeil/SmoothConnectionExistence.lean#L384-L388)

```lean
theorem exists_smoothOrthogonalConnection
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] :
    Nonempty (SmoothOrthogonalConnection d M)
```

### `SymmetryPhysics.Topology.GeometricBordism.hirzebruch_signature_4d_topological`
Source: [`HirzebruchSignature4D.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/DeRhamAndChernWeil/HirzebruchSignature4D.lean#L44-L50)

```lean
theorem hirzebruch_signature_4d_topological
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (O : OrientedAtlas (𝓡 4) M) :
    3 * manifoldSignature 1 M (orientedAtlasToIntManifoldOrientation O) =
      intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M)) 1)
        (intManifoldFundamentalClass 4 M (orientedAtlasToIntManifoldOrientation O))
```

### `SymmetryPhysics.Topology.GeometricBordism.hirzebruch_signature_4d_chernWeil`
Source: [`HirzebruchSignature4D.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/DeRhamAndChernWeil/HirzebruchSignature4D.lean#L58-L64)

```lean
theorem hirzebruch_signature_4d_chernWeil
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (O : OrientedAtlas (𝓡 4) M)
    (conn : SmoothOrthogonalConnection 4 M) :
    (manifoldSignature 1 M (orientedAtlasToIntManifoldOrientation O) : ℝ) =
      (1 / 3 : ℝ) * integralForm (𝓡 4) (stdBasis 4) O (firstPontryaginCurvatureForm conn)
```

### `SymmetryPhysics.Topology.GeometricBordism.deRhamIntegrationHom_firstPontryaginClass_eq_topological`
Source: [`HirzebruchSignature4D.lean`](lean/SymmetryPhysics/Topology/GeometricBordism/DeRhamAndChernWeil/HirzebruchSignature4D.lean#L73-L80)

```lean
theorem deRhamIntegrationHom_firstPontryaginClass_eq_topological
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (O : OrientedAtlas (𝓡 4) M)
    (conn : SmoothOrthogonalConnection 4 M) :
    deRhamIntegrationHom 4 M 4 (firstPontryaginClass conn.toBundleConnection) =
      intTensorRealToRealSingular M 4
        ((1 : ℝ) ⊗ₜ[ℤ] pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := M)) 1)
```

---
