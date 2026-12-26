# SymmetryPhysics

`SymmetryPhysics` is the static reference library of formalized mathematics and theoretical physics in this repository. It contains established results from the literature — Lie theory, representation theory, anomalies, topology, spacetime symmetry, quantum field theory, topological phases, and lattice gauge theory — with **no experimental datasets** and **no project-specific parameter-counting or Occam-scoring code**.

## Boundary rule

`SymmetryPhysics` never imports `EverythingIsALie`. This one-way wall is enforced automatically by [`scripts/lint_lean.py`](../../scripts/lint_lean.py), so downstream Lean projects can depend on `SymmetryPhysics` as a standalone mathematical-physics reference library.

## Directory map

| Directory | Contents |
| --- | --- |
| [`CompactLie/`](CompactLie/) | Classical and exceptional compact Lie groups (`SU/U/PSU(N)`, `Sp/PSp(k)`, `SO/PSO(n)`, `Spin(n)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`), maximal tori, Weyl integration, and Haar–Schur character orthonormality. |
| [`Lie/`](Lie/) | Semisimple Lie algebras, highest-weight existence, Weyl dimension and character formulas, Brauer–Klimyk tensor rules, spinor Bott periodicity, branching rules, and universal cubic/global anomaly proofs. |
| [`Topology/`](Topology/) | Adams spectral-sequence resolutions (`𝒜(1)` / `ℰ(1)`), algebraic bordism (`Spin`, `Pin±`, `Spin-ℤ₄`, `Spinᶜ`, gauge classifying spaces), cobordism, Chern–Weil / Hirzebruch invariants, and the standalone [`GeometricBordism`](Topology/GeometricBordism/README.md) target (15 topic subfolders: smooth-manifold bordism, Thom's `𝔑_*`, Pontryagin–Thom, convergent mod-2 Adams SS, `Ω₅^{Spin}(ℍℙⁿ) ≅ ℤ₂`, and 4D Hirzebruch signature). |
| [`Spacetime/`](Spacetime/) | 4D Poincaré and conformal algebras, Wigner unitary representations, 4D Wightman QFT (Bargmann–Hall–Wightman, Spin–Statistics, free scalar and Dirac instances, Reeh–Schlieder, Jost CPT), Coleman–Mandula, and 𝒩 = 1 super-Poincaré. |
| [`Gauge/`](Gauge/) | Standard Model gauge rigidity and highest-weight anomaly formulas (`StandardModel/`), topological solitons (`Solitons/`), and textbook 1- and 2-loop gauge running equations (`RG/`). |
| [`GeneralizedSymmetries/`](GeneralizedSymmetries/) | Higher-form symmetries, twisted 2-groups, 3+1D `2Rep(G)` and Postnikov lattice gauge theory, and non-invertible spin chains (Kramers–Wannier, Tambara–Yamagami, Lieb–Schultz–Mattis). |
| [`TQFT/`](TQFT/) | Abelian and non-Abelian modular tensor categories (`SU(2)_k`, `SU(N)_1`, `Spin(N)_1`, 16-fold way), 2D/3D Toric Codes, Kitaev Quantum Doubles, Walker–Wang, Turaev–Viro, and WRT surgery. |
| [`LatticeGauge/`](LatticeGauge/) | Lattice gauge theory, Grassmann/Berezin integration, Osterwalder–Schrader positivity, cluster expansions, area laws, Vafa–Witten, and strong-coupling static-light string breaking. |
| [`YangMills2D/`](YangMills2D/) | Exact 2D continuum Yang–Mills theory, heat-kernel measures, Makeenko–Migdal loop equations, cylinder OS reconstruction, Gross–Taylor, Biane master field, and Gross–Witten–Wadia transition. |
| [`QFT2D/`](QFT2D/) | Constructive 2D interacting `φ⁴₂` on the torus and plane (Osterwalder–Schrader axioms and strict non-Gaussianity) and the 2D Schwinger model (`QED₂`). |

## Building

```bash
nice -n 19 lake --no-ansi build SymmetryPhysics
nice -n 19 lake --no-ansi build GeometricBordism
```
