# GeometricBordism

Standalone Lake library target for smooth-manifold bordism, algebraic topology, the convergent mod-2 Adams spectral sequence, `Ω₅^{Spin}(ℍℙⁿ) ≅ ℤ₂`, and the 4D Hirzebruch signature theorem.

Kept as a separate target (`lake build GeometricBordism`) so other work on `SymmetryPhysics` and `EverythingIsALie` builds without compiling this directory. Full verification (`python3 scripts/verify_all.py`) compiles and axiom-audits all three targets.

## Directory map

| Directory | Contents |
| --- | --- |
| [`Manifolds/`](Manifolds/) | Projective spaces (`ℝℙⁿ`, `ℂℙⁿ`, `ℍℙⁿ`), lens spaces, Dold manifolds, Grassmannians, tautological bundles, boundary collars, and compact 1-manifold classification. |
| [`UnorientedBordism/`](UnorientedBordism/) | Collared and uncollared unoriented bordism `𝔑ₙ(X)`, relative bordism pair LES and excision, graded ring `𝔑_*`, and Thom's theorem `𝔑_* ≃ₐ 𝔽₂[xᵢ : i ≠ 2ʲ − 1]`. |
| [`Mod2Cohomology/`](Mod2Cohomology/) | Mod-2 singular homology and cohomology, Mayer–Vietoris, cap product, Künneth, Gysin, Leray–Hirsch, and mod-2 cohomology of projective, Dold, flag, and Grassmannian manifolds. |
| [`Mod2DualityAndWu/`](Mod2DualityAndWu/) | Unconditional mod-2 Poincaré and Lefschetz duality, Wu and Stiefel–Whitney classes, Wu's theorem for the tangent bundle, Pontryagin's theorem, and `ℝℙ²` non-bounding. |
| [`SardAndPontryaginThom/`](SardAndPontryaginThom/) | Euclidean and manifold Sard theorems, regular-value submanifolds, tubular neighborhoods, Thom spaces `MO(k, N)`, mod-2 Thom isomorphism and `𝒜(1)` bridge, and unoriented Pontryagin–Thom. |
| [`TangentialBordism/`](TangentialBordism/) | Clifford `Pin±`/`Spin`/`Spinᶜ` groups, `TangentialStructure`, `SO(N)`-equivariant `θ`-bordism `Ωₙ^θ(X)`, and generalized codimension-`k` Pontryagin–Thom. |
| [`SpinBordism1D/`](SpinBordism1D/) | Intrinsic 1D Spin bordism `Ω₁^{Spin}(pt) ≅ ℤ₂` and its equivalence with embedded `θ`-bordism. |
| [`SteenrodAlgebra/`](SteenrodAlgebra/) | Topological Steenrod squares and Adem relations, the full mod-2 Steenrod algebra `𝒜`, Milnor dual Hopf pairing, and resolution-independent `Ext_𝒜`. |
| [`HomotopyAndSpectra/`](HomotopyAndSpectra/) | Kan complexes, simplicial homotopy groups, loop spaces, Eilenberg–MacLane spaces, Postnikov towers, spectra, stable homotopy groups, and `H^*(H𝔽₂) ≅ 𝒜`. |
| [`SpectralSequencesAndAdams/`](SpectralSequencesAndAdams/) | Exact couples, filtered DGAs, mod-2 Serre spectral sequence, Borel transgression, Serre's `H^*(K(ℤ₂, n))`, and the convergent mod-2 Adams spectral sequence. |
| [`MSpinAndWittenSU2/`](MSpinAndWittenSU2/) | `BSpin`/`MSpin` cohomology (`< 8`), `MSpin` stabilization, Witten `SU(2)` stable map, embedded `Ω₅^{Spin}(ℍℙⁿ) ≅ ℤ₂` (`n ≥ 2`), and the `SU(2)` anomaly-table order bridge. |
| [`OddPrimaryAndFiniteType/`](OddPrimaryAndFiniteType/) | Serre integral finite-generation (`MSpin` finite type) and uniform odd-primary (`p ≥ 3`) torsion vanishing in `π_{k+5}((ℍℙⁿ)_+ ∧ MSpin_k)`. |
| [`IntegralCohomologyAndClasses/`](IntegralCohomologyAndClasses/) | Integral singular homology and cohomology, integral Thom isomorphism, Euler/Chern/Pontryagin classes, integral Poincaré and Lefschetz duality, and manifold signature (`σ(ℂℙ²) = +1`). |
| [`DeRhamAndChernWeil/`](DeRhamAndChernWeil/) | Differential forms, Stokes' theorem, de Rham's theorem, smooth orthogonal connections, Chern–Weil theory, and the 4D Hirzebruch signature theorem (`3σ = ⟨p₁, [M]⟩ = ∫_M p₁(R_∇)`). |
| [`RationalHomotopy/`](RationalHomotopy/) | Rational cohomology, `BSO` and `K(ℤ, m)` rational Serre spectral sequences, rational Whitehead theorem, and `Ω₄^{SO} ⊗ ℚ ≅ ℚ`. |

## Building and reference

- Exact headline statements: [`STATEMENTS.md`](../../../../STATEMENTS.md)
- Build command: `nice -n 19 lake --no-ansi build GeometricBordism`
