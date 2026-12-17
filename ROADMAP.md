# Roadmap

**Goal: become the machine-checked reference for the symmetry layer of four-dimensional physics.**

That means three things, all proved in Lean:

1. which symmetry groups and particle contents are mathematically consistent;
2. what the symmetry of spacetime allows particles to be;
3. how many genuine predictions a model makes.

Two things are out of reach for this or any formalization project, and we do not pretend otherwise: a rigorous interacting quantum field theory in four dimensions (the Yang–Mills mass-gap problem), and an explanation of why the Standard Model's numbers have the values they do.

**How we will know it worked:** other people use it. That means contributions accepted into [Mathlib](https://github.com/leanprover-community/mathlib4), and physicists who have read the formal statements and agree they say what they claim. Line counts and theorem counts do not measure success.

---

## Step 1: Finish, then shrink

- **Close the one open question about measured data.** Prove, for every extension in the 108-model compiled catalog, that none passes a tested prediction on already-measured quantities. Done.
- **Say "prediction" one way everywhere.** Every document reports two numbers separately: predictions about quantities already measured (tested), and predictions about quantities not yet measured (future).
- **Shrink the library.** Move superseded code to `archive/` instead of deleting it. The library everything else depends on should get smaller, with nothing lost that a current result needs.
- **Rewrite everything a person reads** in plain language: this roadmap, the README, the paper, the atlas, and the background chapters.

**Done when:** the whole-catalog proof compiles, the live library is smaller than it is today, and the full verification (`python3 scripts/verify_all.py`) passes.

## Step 2: Representation theory, given to Mathlib

Representation theory (how symmetries act on particles) is the bottleneck for everything after this. We will build it to the standard Mathlib maintainers accept, and contribute it upstream.

- **Highest-weight theory (all-rank classification proved; Mathlib PR prep open).** Every dominant integral weight of a finite-dimensional split semisimple Lie algebra gives a unique irreducible module satisfying the Weyl character and dimension formulas, at every rank over ℂ and over every characteristic-zero field where the algebra is split (with Cartan triangularizability derived automatically on every finite-dimensional module, even over ℚ and ℝ, and a formal `WithWeightOrder` `PartialOrder` instance). Remaining Mathlib PR work is removing the project namespace and Zulip coordination.
- **Weyl character, dimension, spinor, and trace formulas (all-rank & arbitrary-weight SU(N) cubic traces proved).** All-rank Weyl character and dimension formulas, the universal quadratic Dynkin trace, all-rank SO(2k) and SO(2k + 1) spinors with unified mod-8 Bott periodicity, and arbitrary-weight SU(N) (N ≥ 3) cubic anomaly traces are proved. For every N ≥ 3 and every dominant partition, the irreducible highest-weight module simultaneously realizes the Weyl dimension, quadratic Dynkin trace, and full off-Cartan cubic anomaly trace, unifying real-module anomaly soundness across every simple Killing–Cartan family.
- **Exceptional root systems, anomaly safety, and concrete bridges (proved across all five exceptionals).** Concrete root systems for F₄, E₆, E₇, and E₈ match Mathlib's Cartan matrices and prove anomaly safety for every representation, joining SO(3), SO(5), SO(n ≥ 7), Sp(2n), and G₂. Concrete module bridges are proved for G₂, F₄ (52-dim Der(J₃(𝕆)) on 26-dim J₃⁰(𝕆)), E₆ (27-dim), E₇ (133-dim inside sp(56) on 56-dim Freudenthal space with κ = 3 Tr₅₆), and E₈ (248-dim simple algebra with actual commuting Lie subalgebras so(16), e₆ ⊕ su(3), and so(10) ⊕ su(4) and internal direct-sum module branchings 120 ⊕ 128, (78 ⊕ 8) ⊕ 81 ⊕ 81, and (45 ⊕ 15) ⊕ 60 ⊕ 64 ⊕ 64).
- **Compact Lie groups and characters (all four classical compact families proved at all ranks; Spin double covers and exceptionals open).** With Mathlib's normalized Haar measure, Weyl integration formulas and Schur character orthogonality are proved at all ranks for SU(N), U(N), and PSU(N) (N ≥ 2), Sp(k) and PSp(k) (k ≥ 1), SO(2k + 1) (k ≥ 1), and SO(2k) and PSO(2k) (k ≥ 2), plus Spin(4) and Spin(5) = Sp(2). At all ranks, maximal-torus character orthogonality with density |Δ|²/|W| also covers G₂ and F₄. Haar-measure Weyl integration for general Spin(n) covers and the five exceptional compact groups remains open.

Details and Mathlib-gap notes live in [the symmetry library](docs/03-the-symmetry-library.md#highest-weight-representation-theory). Before opening a PR, check live Mathlib PRs and post on the [Lean Zulip](https://leanprover.zulipchat.com/).

**Done when:** at least one piece is merged into Mathlib, and anomaly safety covers every simple Lie algebra from first principles.

## Step 3: Two landmarks

Mathematical work for the done-when criteria is complete; waiting on physicist review.

**An anomaly calculator proven complete.** Give it a symmetry group and bounds on particles, representations, and charges. It lists *every* consistent spectrum within those bounds, proving none is missing.

*Status:* Proved sound and complete for arbitrary compact reductive products across every simple type. Every dominant weight builds an irreducible module realizing the Weyl dimension, quadratic Dynkin trace, and full off-Cartan cubic anomaly trace simultaneously—unconditionally over ℂ and over every split characteristic-zero algebra—so symbolic anomaly cancellation holds iff actual off-Cartan cubic traces vanish. Independent physicist review remains open. See [the symmetry library](docs/03-the-symmetry-library.md#certified-anomaly-enumeration).

**Particles from spacetime symmetry (Wigner's classification).** In two stages:

- First, the finite-dimensional part: momentum orbits (massive, massless, tachyonic, zero), little groups, discrete spin, quantized helicity, the Poincaré algebra of 4D spacetime (10 generators) with Pauli–Lubanski Casimirs, the SL(2, ℂ) spinor bridge, the full Lorentz quotient O(1, 3)/SO⁺(1, 3) ≅ ℤ₂ × ℤ₂, Dirac P/C/CPT, and 4D Majorana–Weyl equivalence and no-go. *Status:* Proved; physicist review pending. See [the symmetry library](docs/03-the-symmetry-library.md#spacetime-symmetry-wigners-momentum-orbits-and-little-groups).
- Second, Wigner's $L^2(\text{orbit}, d^3p/2E)$ unitary representations: proved across all five families (massive spin-$j$, massless helicity, continuous-spin, zero-momentum trivial and $\mathrm{SL}(2,\mathbb{C})$ principal series, tachyonic), with full strong continuity and 10-pair inequivalence. From first principles we prove Bochner's theorem on $\mathbb{R}^4$, SNAG PVM existence/uniqueness, constant-rank direct-integral models, $\mathrm{SU}(2)$ Peter–Weyl, $\mathrm{ISO}(2)$ classification, and non-abelian cocycle reduction, yielding unconditional exhaustiveness on the nonzero causal cone ($p^2 \ge 0, p \ne 0$): positive/past massive (unique $m, j$) and positive/past massless (unique helicity $k/2$ or continuous-spin $(\rho, \varepsilon)$, no $1 < d < \infty$). At $p = 0$, $U$ factors through $\mathrm{SL}(2,\mathbb{C})$ (finite-dimensional irreps trivial). *Non-blocking stretch goals:* infinite-dimensional $p = 0$ $\mathrm{SL}(2,\mathbb{C})$ and tachyonic $\mathrm{SU}(1,1)$ classifications.

Only after that come the full scattering no-go theorems (Coleman–Mandula, Haag–Łopuszański–Sohnius, dynamical CPT, spin-statistics). Their S-matrix hypotheses are subtle; so far we have proved the algebraic last step of Coleman–Mandula (plus the 11-generator Weyl dilatation loophole), the 4D 𝒩 = 1 super-Poincaré algebra with Witten index and 𝒩 = 2 BPS bound, and the 15-generator 4D conformal algebra so(2, 4) ≅ su(2, 2).

**Done when:** the calculator's completeness proof compiles (done), the first stage of Wigner's classification compiles (done), and at least one physicist has reviewed the statements (open).

## Step 4: The Occam's-razor compiler

**The question it answers:** does any model built from Lie-algebra symmetries predict instrument readings better than treating every reading as a free number? The compiler answers this for every consistent Lie model up to a chosen size. It scores models only on measurements with error bars.

It has four parts, joined by one contract.

1. **The menu.** Every consistent Lie model up to a size, with nothing skipped. A model is a gauge group, its particle content, and every interaction term the symmetry allows, each with a free coefficient. The anomaly calculator and the existing operator compilers build it. Each model gets a description length: the number of bits needed to write it down.
2. **The translator.** It takes any menu model and returns predicted readings plus an output-side parameter count, or says it cannot score the model. It has three layers:
   - *From group theory alone (proved):* electric charges, processes the symmetry forbids, mass relations from symmetry breaking, and the running of the force strengths.
   - *Numerical (computed, not proved):* loop-level masses, decay rates and collision rates from standard external tools, with a stated tolerance. Lean checks the inputs and the parameter count.
   - *Detector level (later):* predicted event counts compared with published binned data.
3. **The data.** Instrument readings with uncertainties and correlations, or one-sided limits, each with a citation. Every input is tagged as a direct reading or as inferred through a named model. A model's internal quantities, such as hypercharges or quark charges, are never data.
4. **The scoring.** One joint χ² test per model per view at α = 0.05, fixed before evaluating any data, summing χ² over all tested continuous readings with dof equal to the total tested predictions (one-sided limits stay as hard bounds outside the χ²). Surviving models beat the baseline only if their chance-fit probability is below α · 2^(−L), keeping the infinite-menu false-discovery rate at most α. Models are ranked by output-side parameters, ties stay ties, and every model is compared with a structureless baseline that treats each reading as a free number.

**Every report states:** the size reached, the share of the menu the translator could score, a run on direct readings only next to the full run, and the share of α left for models beyond the size reached.

**Order of work:**
1. The contract and the complete menu. *Done for the one-generation structural box.*
2. The group-theory translator, scored on short-path readings: charge-neutrality limits, neutrino oscillations, limits on proton decay and a muon turning into an electron and a photon, and the W and Z masses. *Done for the one-generation box, with two-sided kernel-checked certificates ruling out continuous `U(1)` and discrete `ℤ_n` symmetries.*
3. Description-length scoring and the first run over a stated box. *Done for a one-generation box of 546 models (at most 6 fermion multiplets, 2 color-singlet scalars) under one combined raw and run-length code (`1 + min(L_raw, L_rle)`). Leftover `α` covers everything outside: three generations, vector-like or uncharged spectra, colored or larger scalars, and other gauge groups. At `α = 0.05`, 312 models are scored; 25 beat the baseline on direct laboratory readings (proved, 171-bit / 103-bit Dirac horizon), and 10 custodial models tie with computed W mass (182-bit `modelInferred` horizon), led by Majorana SM plus `ν_R` and Higgs at 128 bits. Charge neutrality carries every win.*
4. Three generations, cosmology, and the numerical layer. *Three-generation and neutrino-cosmology benchmarks done; numerical layer open. The run-length option was fixed before computing exact lengths (raw 3-gen SM: 285–371 bits). Under one joint `χ²` over all predicted readings, minimal `SU(5)` and Witten `SO(10)` fail; CKM alone gives `p ≈ 0.024`, while jointly `SM_3 + 2/3 ν_R` (`147` bits, `p ≈ 0.19`) and two-scale `126̄_H` `SO(10)` (`147–151` bits, `p ≈ 0.15`) win. KATRIN and KamLAND-Zen's NME band pass all survivors; DESI DR2 (`ΛCDM`) cuts inverted ordering. `2` and `3 ν_R` tie on every current reading; rank-2 has one fewer dial, with future mass-window tests.*
5. Detector-level comparison. *Open.*

Already proved and reusable: parameter and prediction counts for every model in the 108-model catalog, quark, lepton, seesaw and grand-unified Yukawa compilers, a scalar-potential compiler, a certified singlet engine for trilinear and quartic terms, 1-loop and 2-loop running of the force strengths, a χ² selector with provenance tags and one-sided limits, two-sided Abelian lepton-number certificates, and the kernel-checked 546-model one-generation box run ([details](docs/01-what-is-a-parameter.md)).

**Done when:** one run over every consistent Lie model up to a stated size, scored on direct readings at α = 0.05, reports which models, if any, beat the structureless baseline. The report gives the coverage and the remaining α, and every number in it is either proved or labeled as computed. *Met for the stated one-generation structural box; three-generation and neutrino-cosmology benchmarks done; the numerical layer remains open.*

## Step 5: Longer term
- **Generalized symmetries (1-form, discrete 2-group, Tambara–Yamagami, and finite Abelian SymTFT proved; ABJ arithmetic encoded; general categorical & higher-group open).** Proved: AST SU(N) 1-form lattices (σ₁(N)), matter screening, SM ℤ₆/Γ electric and U(1) magnetic 1-form symmetries, discrete 2-group Postnikov 3-cocycles (H³(Bℤ₂, ℤ₂) ≠ 0), Tambara–Yamagami TY(A, χ, ε) fusion categories with full pentagon equations, and finite Abelian SymTFT Z(Vec_{ℤ_N}) bosonic Lagrangian algebras (exact count d(N), electric–magnetic duality (e, m) ↦ (m, e)). Encoded: invertibility arithmetic for rational axial rotations under abelian ABJ anomalies. Full 4D ABJ defect constructions, continuous, and general non-Abelian categorical symmetries remain open.
- **Topology from scratch (5D, 4D, and 3D Dirac η-invariants proved; bordism completeness open).** From Cl(6) on S⁵, we derive η(ℝℙ⁵) = ∓1/8 (Dai–Freed ∓1/16), L₅(4) limits (±5/16, ±3/16), and the Wang–Wen–Witten ℤ₁₆ phase condition 15 n_g + n_{ν_R} ≡ 0 (mod 16) with X = 5(B−L) − 4Y ≡ 1 (mod 4). From Cl(5) on S⁴ with a real quaternionic Kramers operator, we prove η_ℂ(ℝℙ⁴) = ±1/4, the Kramers-halved Pin⁺ Abel limit η(ℝℙ⁴) = ±1/8, and ℤ₁₆ Dai–Freed phase periodicity (bordism invariance on Ω₄^{Pin⁺} is from the literature). From Cl(4) on S³, we prove η(L(m; 1)) = −(m² − 1)/(6m) for all m ≥ 2. Full Spin- and Pin⁺-bordism completeness remains open.
- **Lattice gauge theory.** For all SU(N) (N ≥ 2, with explicit SU(2) and SU(3) QCD benchmarks), we prove finite-volume 4D link-plane Osterwalder–Schrader reflection positivity, complete Mathlib OS Hilbert space reconstruction with variance positivity, symmetric positive-semidefinite Wilson transfer operators, unique gauge-invariant Perron–Frobenius ground states, finite-volume Doeblin spectral-gap lower bounds (vanishing exponentially with spatial volume), exact 1 × 1 single-plaquette bounds (≤ (β/N) exp(βN)), and decoupled R × T product-Haar Wilson-loop area laws (log(N/β) − βN ≤ σ_N(β)). Thermodynamic limits, uniform-in-volume bounds, continuum limits, and the 4D Yang–Mills mass gap remain open.

## Rules for all of this

- **Count on the output side.** Parameters and predictions are always counted by what a theory lets you see, using [the definition in Lean](lean/EverythingIsALie/Foundations/Parameter.lean). Tested and future predictions are reported separately.
- **No tables in place of theorems.** If a hand-entered table is unavoidable for now, the result is marked "encoded", never "proved".
- **Statements before proofs.** Every new statement is reviewed before anyone tries to prove it. Most of this project's past mistakes were in what was stated, not in the proofs.
- **Smaller is better.** Prefer deleting to adding.
