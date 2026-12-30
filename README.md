# Everything Is a Lie

**How many knobs does a theory of physics really have?**
This project gives that question a precise, machine-checked answer. It then uses the answer to sort theories beyond the Standard Model into the ones that genuinely predict something and the ones that only fit.

Everything here is proved in [Lean 4](https://lean-lang.org/), a proof assistant that checks every step. You do not have to trust us: you can rebuild it and the computer will either accept the proofs or refuse them.

---

## The question

The Standard Model of particle physics works astonishingly well, but it has about 19 numbers that must be measured and typed in by hand. It also leaves real things unexplained: neutrinos have mass, dark matter exists, the universe has more matter than antimatter, and something drove inflation.

Every proposed fix adds new physics. The suspicion behind this project's name was blunt: maybe every fix is a lie, in the sense that it always adds at least as many new knobs as the facts it claims to explain. If so, no extension of the Standard Model could ever be more than a curve fit.

To test that, you have to count knobs. And it turns out nobody had a precise definition of one.

## The surprise: what is a "parameter"?

The usual count looks at the equations and counts the adjustable constants in them. That count is fragile. Rewrite the same theory with different variables and the number changes. Hide a knob inside a "choice of model" and it disappears from the count.

We count on the other side instead, at what the theory lets you *see*.

> **A theory's parameter count is the smallest number of dials that could sweep out every outcome the theory allows.**
> **Its prediction count is the number of measurable quantities minus that.**

A worked example. The simplest grand unified theory says that the strengths of the three forces of nature meet at a single high energy. You measure three numbers, but the theory only has two dials: the energy where they meet and the strength they share there. As you turn the dials, the allowed outcomes trace out a two-dimensional surface inside the three-dimensional space of possible measurements. That theory has **2 parameters and makes 1 prediction**.

We proved that this definition behaves the way a fair count should:

- **You can't cheat by rewriting.** Relabeling or reshuffling a theory's internal variables never changes its count.
- **You can't hide knobs.** Any way of sweeping out the outcomes counts, including ways the authors did not intend.
- **A menu doesn't help.** Keeping a list of variants of a theory (even an infinite list) adds no freedom.
- **A prediction is a real risk.** A theory with fewer dials than measurable quantities allows only a zero-volume sliver of the possible outcomes. At finite precision, each prediction shrinks the fraction of outcomes the theory can accommodate by another factor of (measurement precision ÷ range of plausible values). Landing on that sliver is evidence; fitting is not.

This is the precise difference between curve fitting and explaining.

## What we found

Using that definition, the original suspicion is **false**. Theories that genuinely predict do exist. Among the 108 beyond-the-Standard-Model extensions in our compiled multi-sector catalog, every one has either already failed a measurement or makes only future predictions.

The Standard Model's own tested relations (ρ = 1, fermion Yukawa proportionality) are internal to the Standard Model, and single-sector flavor textures such as Gatto–Sartori–Tonin (sin²θ_C = m_d/m_s) and Koide are isolated three-observable formulas rather than complete beyond-the-Standard-Model extensions.

| Theory | Dials | Things you can measure | Predictions | Status |
| --- | :-: | :-: | :-: | --- |
| Simplest grand unification (SU(5), one scale) | 2 | 3 force strengths | **1** | **Ruled out.** The measured strengths do not meet at one point. |
| A specific pattern of neutrino masses (two-zero "A₁" and "A₂" textures) | 5 | 9 neutrino properties | **4** | **Nearly excluded by cosmology (ΛCDM);** double-beta decay is the clean test. |
| Starobinsky inflation | 2 | 3 features of the early-universe ripples | **1** | **Future test, already under pressure.** It locks r = 3(1 − nₛ)². The newest CMB data¹ prefer a tilt that needs more inflation than usual (about 78 e-folds instead of 55–60). |
| The QCD axion (a dark-matter candidate) | 1 | its mass and its coupling to light | **1** | **Not yet tested.** Mass and coupling are locked together. |

¹ ACT DR6 + Planck + lensing + DESI BAO (`arXiv:2503.14452`, 2025) reports nₛ = 0.9743 ± 0.0034; LiteBIRD and CMB-S4 will test r = 3(1 − nₛ)² directly.

In the Occam's-razor runs below, every model that beats the free-number baseline — whether Standard Model or grand unified — does so through one reading: electric-charge neutrality (`q_n, q_p + q_e, q_ν`).

The neutrino pattern is the most interesting entry, because its tests are close:

- **It says neutrinoless double-beta decay should not happen** at the leading level. Any experiment that sees it rules both A₁ and its partner A₂ out, independent of cosmology.
- **It says the three neutrino masses add up to 0.0631–0.0724 eV** for A₁ and **0.0625–0.0716 eV** for A₂ (both proved in Lean). The latest galaxy survey (DESI, 2025)² caps the total at 0.0642 eV under ΛCDM. We prove that bound cuts strictly more than 88% of A₁'s window and more than 81% of A₂'s window, squeezing both surviving patterns into 0.0625–0.0642 eV. Checked 0.0640 eV witnesses for both A₁ and A₂ sit inside the DESI limit, while A₁'s 0.0671 eV witness is excluded.

² DESI DR2 + CMB (`arXiv:2503.14744`, 2025) sets Σm_ν < 0.0642 eV at 95% CL in ΛCDM. Under NuFIT 6.0 oscillation bounds, Lean proves 0.00369 < m₁ < 0.00838 eV (0.0631–0.0724 eV) for A₁ and 0.00331 < m₁ < 0.00808 eV (0.0625–0.0716 eV) for A₂ (0.0594–0.0727 eV for M_ee = 0 alone). Because the cosmological bound assumes ΛCDM, double-beta decay is the clean model-independent test.

The bottom line: among the 108 beyond-the-Standard-Model extensions in our compiled multi-sector catalog, **none has yet passed a test on quantities that are already measured.** We proved this across every extension in the catalog.

We also ran an Occam's-razor compiler at `α = 0.05` across a one-generation box of 546 anomaly-free SM-like models and a 360-model multi-group, multi-generation bordism-filtered box (`SM_3` + vector-like/colored/extended scalars, `SU(5)`, `SO(10)`, Pati–Salam, and `U(1)_X`). Automatic SSB checks retain 164 viable vacua (116 direct winners, 7 clean-pheno / 2 `Spin-ℤ₄`-clean survivors); leftover `α` covers everything outside both boxes.

Separate correlated numerical (`(S, T)`, ATLAS `(κ_V, κ_F)`, MEG II/Super-K/HFLAV, Yukawa-coupled 2-loop RG), binned (`rawDirect` Daya Bay 6-AD raw IBD counts and OPAL/LEP $Z$-lineshape proving $N_\nu = 3$, plus `modelInferred` LHC Run-2 $H \to \gamma\gamma$ bins), and published HEPData collider/flavor SMEFT runs (`2499` BNC dim-6 Warsaw parameters via `paramsOn`; ATLAS Run-2 Higgs, PDG 2024 `M_W`, HFLAV rare flavor, and separate LEP/SLD `Z`-pole diagnostic with continuous 1-parameter linearized profile-`χ²` scans across singlet, triplet, `Z'`, and `S_3` leptoquark) select 3-generation SM (`occamSelect = some SM_3`) while excluding minimal `SU(5)`, chiral 4th generation, and large-mixing distortions.

On direct laboratory readings alone (proved group-theory verdicts, two-sided Abelian symmetry certificates, and the GEMMA reactor `q_ν` limit), 312 models are scored and 25 beat a structureless free-number baseline under a single combined raw and run-length prefix-free code (`171`-bit horizon; `103` bits for one-dial Dirac), led by Majorana Standard Model plus `ν_R` and Higgs at 128 bits. Adding the computed two-loop W mass (`182`-bit `modelInferred` horizon) narrows the minimum-parameter tie to 10 custodial models. Electric-charge neutrality carries every win, and this holds for this box rather than all Lie models.

For three generations, the run-length option was added after a rough 300-bit estimate showed three-generation SM spectra would exceed the direct-reading bit budget under the raw code, and was fixed before computing exact lengths. Under the raw code alone, no three-generation SM beats the baseline (285–371 bits). Direct readings alone cannot distinguish broken `SU(5)` from the SM.

When every model faces all readings its translator predicts under one joint `χ²` test at `α = 0.05` (adding model-inferred gauge couplings, running-derived `M_X` proton decay, `Y_d = Y_e` mass ratios, 2-loop `M_W`, and CKM first-row unitarity), minimal broken `SU(5)` (`107` bits, even with light `24_H` thresholds) and single-`10_H` Witten `SO(10)` (`159` bits) are ruled out.

CKM first-row unitarity alone gives `χ² ≈ 5.12` (`p ≈ 0.024`, sensitive to `|V_ud|` radiative corrections). Under the pre-registered joint test, both three-generation SM plus 2 or 3 `ν_R` (`147` bits, `χ² ≈ 6.20` on 4 dof, `p ≈ 0.19`) and two-scale `SO(10)` with `10_H + 126̄_H` (`147–151` bits, `χ² ≈ 5.26` on 3 dof, `p ≈ 0.15`, one extra tested dial, assuming the SM-preserving vacuum) pass and beat the baseline in every view.

Adding direct KATRIN (`m_β < 0.45 eV`) and KamLAND-Zen 800 (nuclear-matrix-element band `0.028–0.122 eV`) passes every surviving three-generation model and leaves the laboratory headline unchanged. Under flat `ΛCDM`, DESI DR2 (`Σm_ν < 0.0642 eV`) removes the inverted-ordering dial region (`Σm_ν > 0.097 eV`) while all four winners survive in normal ordering. `SM_3 + 2 ν_R` and `3 ν_R` tie on every current reading; rank-2 has one fewer mass dial (`m_lightest = 0`, future tests `0.0579 < Σm_ν < 0.0601 eV` and `0.0009 < m_{ββ} < 0.0043 eV`), whereas free-`m₁` models receive only a parameter constraint `m₁ < 0.0049 eV`.

## The other half: a checked library of symmetry facts

To count knobs, the project first had to build the mathematics of the symmetries that particle physics is made of. Some highlights, all machine-checked:

- **Which symmetry groups are automatically safe.** For SU(2), SO(3), SO(5) and SO(n) for n ≥ 7, Sp(2n), and all five exceptional groups (G₂, F₄, E₆, E₇, E₈), every finite-dimensional representation is free of the cubic gauge anomaly (a quantum inconsistency). SU(n) for n ≥ 3 is not.
- **Complete highest-weight classification and all-rank spinors.** Every dominant integral weight of a semisimple Lie algebra gives exactly one irreducible representation, with the dimension and character Weyl predicted. Lean proves this at every rank, over ℂ and over any characteristic-zero field where the algebra is split. All-rank SO(n) spinors satisfy unified mod-8 Bott periodicity.
- **Why the Standard Model's charges are fixed, and what its line operators can be.** Once the quark doublet carries hypercharge, anomaly cancellation fixes one generation's hypercharges up to an overall scale (and a u↔d relabelling), while a right-handed neutrino opens one extra direction (B − L). Across all four global forms (SU(3) × SU(2) × U(1))/Γ, the discrete electric 1-form symmetry is ℤ₆/Γ and the magnetic 1-form symmetry is U(1).
- **How the Standard Model fits inside bigger theories, and compact Haar–Weyl integration.** Explicit embeddings into SU(5), Pati–Salam, and SO(10), universal arbitrary-weight SU(N) cubic anomaly traces, unconditional Brauer–Klimyk tensor multiplicities, concrete module bridges for G₂, F₄, E₆, E₇ (56-dim), and commuting subalgebras and internal branchings inside E₈, plus unconditional Mathlib Haar–Weyl integration and Schur character orthonormality across every classical and exceptional simple compact Lie group: SU/U/PSU(N), Sp/PSp(k), SO(2k+1), SO/PSO(2k), all-dim Clifford Spin(n), G₂, F₄, E₆, E₇, and E₈.
- **Spacetime symmetry, 4D Wightman QFT, and ten dimensions.** 1-/2-loop beta-functions, 4D Poincaré algebra, and all-four-orbit 4D Wigner classification (`p² > 0`, `p² = 0`, `p = 0`, `p² < 0`: Bochner/SNAG, Mackey, Harish-Chandra `SL(2, ℂ)`/`SU(1, 1)`, spacelike Mackey); `SO(1,3;ℂ)`, Jost points, Källén–Lehmann, `n`-point BHW, multilinear Schwartz kernel theorem, 4D Wightman reconstruction (cluster ↔ unique vacuum), Reeh–Schlieder, Spin–Statistics, Dynamical CPT (`Θ² = 1` / `(-1)^F`), and 4D Haag's theorem & Jost–Schroer free-field characterization (`m > 0`, sharp-time assumption, `n ≤ 4` from Lorentz covariance, free `c`-number commutator & all-`n` Wightman equality); exact 1975 4D Osterwalder–Schrader reconstruction on `𝒮₀(ℝ^{4n})`, Coleman–Mandula, HLS, `𝒩 = 1` SUSY, `so(2,4) ≅ su(2,2)`, and 10D Green–Schwarz 496.
- **Generalized symmetries and topological phases.** 1-form lattices, twisted 2-groups, 3+1D 2Rep(G), Tambara–Yamagami and Kramers–Wannier chains, 2D/3D Toric Codes, Walker–Wang, Kitaev Doubles, modular tensor categories (Fibonacci, Ising, SU(2)_k CIZ ADE, SU(N)_1, Spin(N)_1/(E₈)_1, 16-fold way), and 3D Turaev–Viro and WRT surgery.
- **Algebraic bordism, cobordism, and Dirac $\eta$-invariants.** 𝒜(1)/ℰ(1) Adams resolutions, Dirac η-invariants (unconditional spectral flow, finite-mode cylinder APS model, flat/`(4k+2)`-dim local index-density vanishing, concrete `ℝℙ⁵/ℝℙ⁴/ℝℙ²/L₅` `ξ mod ℤ` orders, plus conditional APS bordism invariance keeping the bulk density integral; analytic PDE APS index theorem open), algebraic Spin/Pin±/Spin-ℤ₄/Spinᶜ/gauge-group bordism completeness, Wu–Adem cobordism relations, Hirzebruch multiplicative sequences, Van der Blij, Arf/Brown–Kervaire, and 4D algebraic curvature/Hitchin–Thorpe bounds.
- **2D continuum Yang–Mills.** All-genus Haar-derived U(1)/SU(2)/SU(N) Wilson-lattice limits, Lévy's master field (finite planar maps; infinite `C¹` star-shaped/bouquet/grid families; automatic PSLG subdivision, `V - E + F = 2`, positive Lebesgue areas, and `U(N)/SU(N)` limits for all generic closed polygons with L-shape, bowtie, double-square, and trefoil-shadow witnesses; and the general curved `C¹` inscribed-polygon approximation limit for every generic immersed `C¹` loop—stabilizing the curve's own planar map, converging on every face area, with non-star-shaped horseshoe witness `5π²/12`, `N → ∞` first; non-`C¹` finite-length curves open), Douglas–Kazakov, and GWW.
- **Constructive interacting 2D $\phi^4_2$.** Interacting $\phi^4_2$ on $T^2$, periodic $\mathbb{R}^2$ (`u₄ < 0`; deep-well broken phase: averages `≥ σ/4` and `≤ −σ/4`, LRO `≥ σ²/8`, `≥ 2`-dim invariant vacuum subspace, no rotation symmetry/purity), and Half-Dirichlet $\mathbb{R}^2$ (`ISO(2)/SO(2)`, all-`n` Wightman axioms except vacuum uniqueness for `m > 0, λ ≥ 0`; weak-coupling `0 < λ ≤ c₀′ m²`, `c₀′ < 10^(-10^25)`: mass gap, unique vacuum, `u₄ < 0`, non-Gaussian 4-point Wightman).
- **2D Schwinger $\mathrm{QED}_2$ and sine-Gordon.** `QED₂` determinant-to-massive-photon bridge, derived `|ϑ₁/η|²` determinant, three-sector torus integral (massless `θ`-independence, Sachs–Wipf `Q = ±1` condensate & `A → ∞` limit `e^{±iθ} m_γ e^γ / (4π)` at `m_f = 0` first, `Q = ±2`/`0` clustering, infinite-volume limit `-(m_γ e^γ / (2π)) cos θ` of the finite-volume slope at `m_f = 0`, `(1/π) log(1/(m_γ ε))` UV divergence & chiral susceptibility difference, and first-order shift `2 m_γ e^γ cos θ` of the input bosonized potential), multi-flavor `N_f ≥ 2` `QED₂`, sine-Gordon (`β² < 4π` measure & `β² = 4π` `log N` divergence), twist-averaged torus bosonization, and Carleman `det_2` (non-perturbative finite-`m_f` `QED₂` & `β² = 4π` measure open).
- **4D lattice gauge theory and lattice QCD.** 4D `ℤ₂`, `ℤ_N`, and `U(1)` Villain deconfinement and self-duality (`ℤ_N` all-`β` torus/box free-energy self-duality `3 log(N/(2πβ))`, free Wilson ↔ cold 't Hooft duality, and three strictly separated ranges of `β` on cold BC for `N ≥ 1069`), small-`β` area laws, large-`β` `ℤ₂` length and sharp `U(1)` Coulomb bounds, fractional `U(1)` 't Hooft loops (two-sided small-`β` perimeter law, arbitrary-size large-`β` rectangular bounds at small `‖α‖`, `β → ∞` static `1/R` potential), `U(1)` no-mass-gap (`β ≥ 170`), DLR existence + small-`β` uniqueness, large-`β` `ℤ₂` BC independence, OS spaces + small-`β` gap, strong-coupling `SU(N)` gap, and 4D Wilson QCD.

For smooth-manifold bordism, broader quantum topology, topological field theories, tensor categories, and related open topics beyond the algebraic bordism and four-dimensional symmetry tools used here, see [formal-math-library/quantum-topology](https://github.com/formal-math-library/quantum-topology).

## Where this is going

The direction is to become **the machine-checked reference for the symmetry layer of four-dimensional physics**: which symmetries and particle contents are consistent, what spacetime symmetry allows, and how many real predictions a model makes. The plan, in three steps:

1. **Get small and sharp.** Retire superseded material and keep the library focused on the active results.
2. **Give the foundations away.** Contribute the representation theory to [Mathlib](https://github.com/leanprover-community/mathlib4), Lean's shared mathematics library, so anyone can build on it.
3. **Build tools physicists can use.** A calculator that provably finds *every* anomaly-free set of particles for a given symmetry, the classification of particles by how they move through spacetime, and a "predictivity compiler" that takes a model and reports its true knob count.

Success means other people use it: accepted contributions to Mathlib, and physicists who have read and agreed with the statements. Line counts don't count. The details are in [ROADMAP.md](ROADMAP.md).

## What this project does *not* claim

- It does not explain why the Standard Model's numbers have the values they do.
- It does not solve the four-dimensional Yang–Mills mass-gap problem or build a rigorous interacting quantum field theory in four dimensions.
- Experimental numbers (from the Particle Data Group, NuFIT, Planck, ACT DR6 and DESI DR2) enter as stated inputs. Lean checks the mathematics *given* those numbers; it does not check the experiments.

## Check it yourself

You need [Lean 4](https://lean-lang.org/install/) (version pinned in `lean-toolchain`) and Python 3.

The Lean codebase is split into two Lake targets under `lean/`:

- **[`SymmetryPhysics`](lean/SymmetryPhysics/README.md)** — static reference library of formalized mathematics and theoretical physics from the literature (no experimental data, never imports `EverythingIsALie`).
- **[`EverythingIsALie`](lean/EverythingIsALie/README.md)** — this project's custom code: experimental datasets, output-side parameter counting, predictivity analyses, model translators, likelihood forward maps, and the Occam's-razor compiler.

```bash
lake build EverythingIsALie                   # build the project library + its SymmetryPhysics dependencies
lake build SymmetryPhysics EverythingIsALie   # compile SymmetryPhysics + EverythingIsALie
python3 scripts/verify_all.py                 # full lint, catalog, citation, build, and kernel axiom audit
python3 scripts/verify_all.py --project-only  # fast check for EverythingIsALie changes
```

"Checked" means: no unfinished proofs, no unverified computation shortcuts, and no axioms beyond the three standard ones Lean's mathematics library uses.

Where to find the main results:

| Result | File |
| --- | --- |
| The definition of a parameter, and why it is fair | [`EverythingIsALie/Parameters/Parameter.lean`](lean/EverythingIsALie/Parameters/Parameter.lean) |
| The finite-precision "each prediction is a real risk" bound | [`EverythingIsALie/Parameters/ParameterBridge.lean`](lean/EverythingIsALie/Parameters/ParameterBridge.lean) |
| The neutrino patterns (A₁ and A₂), sharp A₁/A₂ mass windows, and simplest grand unification | [`EverythingIsALie/Parameters/CorePhysicsParameters.lean`](lean/EverythingIsALie/Parameters/CorePhysicsParameters.lean), [`EverythingIsALie/Parameters/A1SharpMassBound.lean`](lean/EverythingIsALie/Parameters/A1SharpMassBound.lean), [`EverythingIsALie/Parameters/TwoZeroA2Parameters.lean`](lean/EverythingIsALie/Parameters/TwoZeroA2Parameters.lean), [`EverythingIsALie/Parameters/A2SharpMassBound.lean`](lean/EverythingIsALie/Parameters/A2SharpMassBound.lean) |
| Inflation and the axion | [`EverythingIsALie/Predictivity/CosmoAndAxionJacobianRank.lean`](lean/EverythingIsALie/Predictivity/CosmoAndAxionJacobianRank.lean) |
| Which symmetry groups are anomaly-safe | [`SymmetryPhysics/Lie/Anomalies/MathlibClassicalAndG2AnomalyMaster.lean`](lean/SymmetryPhysics/Lie/Anomalies/MathlibClassicalAndG2AnomalyMaster.lean), [`SymmetryPhysics/Lie/Algebras/ExceptionalF4.lean`](lean/SymmetryPhysics/Lie/Algebras/ExceptionalF4.lean), [`SymmetryPhysics/Lie/Algebras/ExceptionalE8E7E6.lean`](lean/SymmetryPhysics/Lie/Algebras/ExceptionalE8E7E6.lean) |
| All-rank highest-weight classification, universal SU(N) anomaly soundness, spinors, and classical/exceptional Mathlib Haar–Weyl integration | [`SymmetryPhysics/Lie/Representations/CartanWeylExistence.lean`](lean/SymmetryPhysics/Lie/Representations/CartanWeylExistence.lean), [`SymmetryPhysics/Lie/Algebras/SplitTriangularizability.lean`](lean/SymmetryPhysics/Lie/Algebras/SplitTriangularizability.lean), [`SymmetryPhysics/Lie/Anomalies/UniversalAnomalySoundnessMaster.lean`](lean/SymmetryPhysics/Lie/Anomalies/UniversalAnomalySoundnessMaster.lean), [`SymmetryPhysics/Lie/Representations/SpinorBottPeriodicity.lean`](lean/SymmetryPhysics/Lie/Representations/SpinorBottPeriodicity.lean), [`SymmetryPhysics/CompactLie/General/LieGeneralHaarWeyl.lean`](lean/SymmetryPhysics/CompactLie/General/LieGeneralHaarWeyl.lean), [`SymmetryPhysics/CompactLie/E7/HaarWeylIntegration.lean`](lean/SymmetryPhysics/CompactLie/E7/HaarWeylIntegration.lean), [`SymmetryPhysics/CompactLie/E8/HaarWeylIntegration.lean`](lean/SymmetryPhysics/CompactLie/E8/HaarWeylIntegration.lean) |
| Why the Standard Model's charges are fixed, generalized symmetries, topology, constructive 2D φ⁴₂, and lattice/2D continuum gauge theory | [`SymmetryPhysics/Gauge/StandardModel/StandardModelRigidity.lean`](lean/SymmetryPhysics/Gauge/StandardModel/StandardModelRigidity.lean), [`SymmetryPhysics/GeneralizedSymmetries/HigherForm/HigherFormOneFormSymmetries.lean`](lean/SymmetryPhysics/GeneralizedSymmetries/HigherForm/HigherFormOneFormSymmetries.lean), [`SymmetryPhysics/GeneralizedSymmetries/TwoGroupAnd2Rep/TwoRepGD8Q8Bridge.lean`](lean/SymmetryPhysics/GeneralizedSymmetries/TwoGroupAnd2Rep/TwoRepGD8Q8Bridge.lean), [`SymmetryPhysics/GeneralizedSymmetries/TwoGroupAnd2Rep/TwoGroupLattice3DSpectrum.lean`](lean/SymmetryPhysics/GeneralizedSymmetries/TwoGroupAnd2Rep/TwoGroupLattice3DSpectrum.lean), [`SymmetryPhysics/Topology/AdamsBordism/GlobalAnomalyBordismMaster.lean`](lean/SymmetryPhysics/Topology/AdamsBordism/GlobalAnomalyBordismMaster.lean), [`SymmetryPhysics/Topology/Cobordism/DoldManifoldAndThomCobordism.lean`](lean/SymmetryPhysics/Topology/Cobordism/DoldManifoldAndThomCobordism.lean), [`SymmetryPhysics/YangMills2D/Continuum/ContinuumMaster.lean`](lean/SymmetryPhysics/YangMills2D/Continuum/ContinuumMaster.lean), [`SymmetryPhysics/QFT2D/Phi42D/HalfDirichlet/UnconditionalPhi4R2SO2.lean`](lean/SymmetryPhysics/QFT2D/Phi42D/HalfDirichlet/UnconditionalPhi4R2SO2.lean), [`SymmetryPhysics/LatticeGauge/SUN/D4CoupledAreaLaw.lean`](lean/SymmetryPhysics/LatticeGauge/SUN/D4CoupledAreaLaw.lean), [`SymmetryPhysics/LatticeGauge/SUN/D4OSBulkTransfer.lean`](lean/SymmetryPhysics/LatticeGauge/SUN/D4OSBulkTransfer.lean), [`SymmetryPhysics/LatticeGauge/LatticeQCD/OSPositivity.lean`](lean/SymmetryPhysics/LatticeGauge/LatticeQCD/OSPositivity.lean), [`SymmetryPhysics/YangMills2D/LargeN/GrossWittenWadiaTransition.lean`](lean/SymmetryPhysics/YangMills2D/LargeN/GrossWittenWadiaTransition.lean) |
| Spacetime symmetry and 4D Wightman QFT (Poincaré algebra, Wigner L² reps, unconditional n-point BHW & distributional CPT, operator-locality Spin–Statistics, free scalar/Dirac full local antiunitary Θ, unconditional free-scalar local Reeh–Schlieder, algebraic Coleman–Mandula, 4D SUSY & so(2,4) ≅ su(2,2)) | [`SymmetryPhysics/Spacetime/Symmetries/PoincarePauliLubanski.lean`](lean/SymmetryPhysics/Spacetime/Symmetries/PoincarePauliLubanski.lean), [`SymmetryPhysics/Spacetime/Wigner/L2Representations.lean`](lean/SymmetryPhysics/Spacetime/Wigner/L2Representations.lean), [`SymmetryPhysics/Spacetime/Wigner/MasslessL2Representations.lean`](lean/SymmetryPhysics/Spacetime/Wigner/MasslessL2Representations.lean), [`SymmetryPhysics/Spacetime/Wigner/L2StrongContinuity.lean`](lean/SymmetryPhysics/Spacetime/Wigner/L2StrongContinuity.lean), [`SymmetryPhysics/Spacetime/Symmetries/DiscreteLorentzAndDiracCPT.lean`](lean/SymmetryPhysics/Spacetime/Symmetries/DiscreteLorentzAndDiracCPT.lean), [`SymmetryPhysics/Spacetime/Wightman/BargmannHallWightmanN.lean`](lean/SymmetryPhysics/Spacetime/Wightman/BargmannHallWightmanN.lean), [`SymmetryPhysics/Spacetime/Wightman/UnconditionalDynamicalCPT4D.lean`](lean/SymmetryPhysics/Spacetime/Wightman/UnconditionalDynamicalCPT4D.lean), [`SymmetryPhysics/Spacetime/Wightman/FreeScalarFullCPT4D.lean`](lean/SymmetryPhysics/Spacetime/Wightman/FreeScalarFullCPT4D.lean), [`SymmetryPhysics/Spacetime/Wightman/FreeDiracFullCPT4D.lean`](lean/SymmetryPhysics/Spacetime/Wightman/FreeDiracFullCPT4D.lean), [`SymmetryPhysics/Spacetime/Wightman/FreeScalarReehSchliederCyclicity4D.lean`](lean/SymmetryPhysics/Spacetime/Wightman/FreeScalarReehSchliederCyclicity4D.lean), [`SymmetryPhysics/Spacetime/Wightman/PureWightmanSpinStatistics4D.lean`](lean/SymmetryPhysics/Spacetime/Wightman/PureWightmanSpinStatistics4D.lean), [`SymmetryPhysics/Spacetime/Wightman/PureWightmanFreeDirac4D.lean`](lean/SymmetryPhysics/Spacetime/Wightman/PureWightmanFreeDirac4D.lean), [`SymmetryPhysics/Spacetime/Symmetries/ColemanMandulaAlgebra.lean`](lean/SymmetryPhysics/Spacetime/Symmetries/ColemanMandulaAlgebra.lean), [`SymmetryPhysics/Spacetime/Symmetries/HaagLopuszanskiSohniusSUSY.lean`](lean/SymmetryPhysics/Spacetime/Symmetries/HaagLopuszanskiSohniusSUSY.lean), [`SymmetryPhysics/Spacetime/Symmetries/ConformalAlgebraSO24.lean`](lean/SymmetryPhysics/Spacetime/Symmetries/ConformalAlgebraSO24.lean) |
| Occam's-razor compiler: multi-group/bordism-filtered menus, automatic SSB/vacuum & translator, Yukawa 2-loop RG, 360/360 post-tree-level translators & unified 360-model Occam run (`48` SM EW/Higgs, `288` GUTs at 1 loop + 22-model 3-way gauge-only, `MS̄` `y_t`-coupled, & Weinberg–Hall multiplet-threshold 2-loop `SO(10)` audits + minimal-Higgs 2-loop `b–τ` (for Yukawa threshold corrections up to `15%`) and `t–b–τ` unification exclusions, `24` full-matrix `U(1)_X`, joint `Obs 9` `paramsOn` ranking across all `118`/`140` survivors & correlated `Obs 9` Kraft control), correlated/binned runs, dim-6 SMEFT Warsaw `paramsOn` (`2499` BNC), & published HEPData SMEFT Occam + profile-`χ²` scan | [`EverythingIsALie/Occam/Runs/FullOccamPredictivityCompilerMaster.lean`](lean/EverythingIsALie/Occam/Runs/FullOccamPredictivityCompilerMaster.lean), [`EverythingIsALie/Occam/Runs/MultiGroupOccamMenu.lean`](lean/EverythingIsALie/Occam/Runs/MultiGroupOccamMenu.lean), [`EverythingIsALie/Translators/Models/SSBAndVacuumCompiler.lean`](lean/EverythingIsALie/Translators/Models/SSBAndVacuumCompiler.lean), [`EverythingIsALie/Translators/Models/GeneralModelTranslator.lean`](lean/EverythingIsALie/Translators/Models/GeneralModelTranslator.lean), [`EverythingIsALie/Occam/Runs/AutomatedMultiGroupOccamRun.lean`](lean/EverythingIsALie/Occam/Runs/AutomatedMultiGroupOccamRun.lean), [`EverythingIsALie/Translators/Models/YukawaCoupledTwoLoopRG.lean`](lean/EverythingIsALie/Translators/Models/YukawaCoupledTwoLoopRG.lean), [`EverythingIsALie/Translators/Models/OneLoopEWTranslator/SM48OneLoopRun.lean`](lean/EverythingIsALie/Translators/Models/OneLoopEWTranslator/SM48OneLoopRun.lean), [`EverythingIsALie/Translators/Models/GUTThresholdUnification/GUT288AuditMaster.lean`](lean/EverythingIsALie/Translators/Models/GUTThresholdUnification/GUT288AuditMaster.lean), [`EverythingIsALie/Translators/Models/U1XTranslator/U1X24AuditMaster.lean`](lean/EverythingIsALie/Translators/Models/U1XTranslator/U1X24AuditMaster.lean), [`EverythingIsALie/Occam/Runs/Unified360Occam/Unified360OccamMaster.lean`](lean/EverythingIsALie/Occam/Runs/Unified360Occam/Unified360OccamMaster.lean), [`EverythingIsALie/Occam/Runs/Unified360OccamV2/Unified360OccamV2Master.lean`](lean/EverythingIsALie/Occam/Runs/Unified360OccamV2/Unified360OccamV2Master.lean), [`EverythingIsALie/Occam/Runs/SO10TwoLoopYukawa/SO10TwoLoopYukawaMaster.lean`](lean/EverythingIsALie/Occam/Runs/SO10TwoLoopYukawa/SO10TwoLoopYukawaMaster.lean), [`EverythingIsALie/Occam/Runs/SO10ThresholdsAndBTau/SO10ThresholdsAndBTauMaster.lean`](lean/EverythingIsALie/Occam/Runs/SO10ThresholdsAndBTau/SO10ThresholdsAndBTauMaster.lean), [`EverythingIsALie/Occam/Runs/CorrelatedNumericalOccamLayer.lean`](lean/EverythingIsALie/Occam/Runs/CorrelatedNumericalOccamLayer.lean), [`EverythingIsALie/Occam/Runs/DetectorLevelOccamRun.lean`](lean/EverythingIsALie/Occam/Runs/DetectorLevelOccamRun.lean), [`EverythingIsALie/Parameters/SMEFTWarsawParameterCount.lean`](lean/EverythingIsALie/Parameters/SMEFTWarsawParameterCount.lean), [`EverythingIsALie/Data/HEPDataColliderDatasets.lean`](lean/EverythingIsALie/Data/HEPDataColliderDatasets.lean), [`EverythingIsALie/Occam/Runs/HEPDataSMEFTOccamRun.lean`](lean/EverythingIsALie/Occam/Runs/HEPDataSMEFTOccamRun.lean), [`EverythingIsALie/Occam/Runs/HEPDataSMEFTProfileScan.lean`](lean/EverythingIsALie/Occam/Runs/HEPDataSMEFTProfileScan.lean) |

## Read further

- **The paper:** [`paper/`](paper/) (build the PDF with `python3 scripts/build_paper_pdf.py`).
- **The visual atlas:** open [`atlas/index.html`](atlas/index.html) in a browser. It works offline.
- **Background chapters:** [`docs/`](docs/README.md).
- **Related Lean 4 library:** [`formal-math-library/quantum-topology`](https://github.com/formal-math-library/quantum-topology) for smooth-manifold bordism, quantum topology, tensor categories, and topological field theories.

## License

Copyright 2026 William DeGraaf. Licensed under the [Apache License, Version 2.0](LICENSE).
