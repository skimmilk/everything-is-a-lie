# EverythingIsALie

`EverythingIsALie` is the custom project library built on top of [`SymmetryPhysics`](../SymmetryPhysics/README.md). It holds the experimental datasets, output-side parameter counting, predictivity classifications, automated model translators, likelihood forward maps, and the Occam's-razor compiler.

## Directory map

| Directory | Contents |
| --- | --- |
| [`Data/`](Data/) | Encoded experimental measurements, covariance matrices, detector-binned counts, and future sensitivity benchmarks (PDG 2024, NuFIT 6.0, LEP/OPAL, Daya Bay, LHC, DESI DR2, KATRIN, KamLAND-Zen). |
| [`Parameters/`](Parameters/) | Output-side parameter and prediction definitions (`Parameter.lean`, `ParameterBridge.lean`) and parameter counts for the Standard Model, electroweak/flavor sectors, dark matter, axions, and two-zero neutrino textures. |
| [`Predictivity/`](Predictivity/) | Jacobian-rank predictivity theorems, seesaw and flavon analyses, two-zero and three-zero texture classifications, cosmological obstructions, and future testability windows. |
| [`Translators/Invariants/`](Translators/Invariants/) | Certified root-system, Freudenthal, Racah–Speiser, trilinear Yukawa, and quartic scalar singlet compilers. |
| [`Translators/Models/`](Translators/Models/) | Automated group-theory, spontaneous symmetry breaking, scalar-potential, Yukawa/flavor, GUT-breaking, two-loop beta, and Abelian/lepton-number symmetry compilers. |
| [`Likelihood/`](Likelihood/) | Electroweak forward maps (Sirlin, Awramik two-loop `M_W`), two-loop RG `χ²` windows, detector-binned likelihoods, cosmology and lab neutrino limits, PDG coupling boxes, and UV fixed-point bounds. |
| [`Occam/Core/`](Occam/Core/) | Prefix-free Kraft and run-length codebooks, Occam menu contracts, box solvers, automated theory search, and structural menu theorems. |
| [`Occam/Runs/`](Occam/Runs/) | Compiled Occam's-razor benchmark runs (one-generation, three-generation, multi-group, description-length, cosmology, detector-level, correlated numerical, and master compiler theorems). |

## Fast local build and verification

Building `EverythingIsALie` compiles only this library and the subset of `SymmetryPhysics` it imports:

```bash
nice -n 19 lake --no-ansi build EverythingIsALie
python3 scripts/verify_all.py --project-only
```
