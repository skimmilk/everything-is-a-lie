# What is a parameter?

A theory's parameter count is a property of what it lets you measure, not of how its equations are written. Count dials on the output side, and the familiar ambiguities disappear.

## Why counting symbols in equations fails

Counting adjustable constants in a Lagrangian is fragile. Two physicists can write the exact same theory and get different counts.

- **Rewriting changes the count.** Replacing one coupling $g$ by $g_1 + g_2$ adds a symbol without changing a single physical outcome.
- **Unobservable inputs inflate the count.** A heavy particle that decouples from every experiment still contributes symbols to the equations.
- **Hidden choices vanish from the count.** A physicist can freeze a constant to a convenient number and call it a "model assumption." The knob disappears from the symbol tally even when it was chosen to match the data.

To distinguish genuine explanation from curve fitting, the count must depend only on the set of outcomes a theory allows.

## The output-side definition

Suppose an experiment measures $n$ real numbers. Together, those measurements define a point in $n$-dimensional observable space $\mathbb{R}^n$. A theory specifies a subset $S \subseteq \mathbb{R}^n$ of outcomes that it can produce.

> **Parameter:** A theory's parameter count $r$ is the smallest whole number of real dials whose smooth images can cover the allowed outcome set $S$ (using at most countably many patches).
>
> **Prediction:** A theory's prediction count is $n - r$, the number of measurable quantities minus its parameter count.

Nothing in this definition mentions fields, equations, or how the authors chose to parametrize their model. A theory is evaluated strictly by the geometry of the outcomes it permits.

If a theory allows every outcome in an open region of $\mathbb{R}^n$, its outcome set has positive volume. Its parameter count is $r = n$, and it makes $0$ predictions. It can fit anything in that region.

## Worked example: simplest SU(5) unification

The simplest grand unified theory unifies the three Standard Model forces at a single high energy. At low energy, experiments measure three force strengths: the electromagnetic coupling, the weak mixing angle, and the strong coupling. Together, they form a point in three-dimensional observable space ($n = 3$).

At one loop, the theory has only two dials: the unification energy and the shared force strength there. Turning those two dials sweeps out a smooth two-dimensional surface inside the three-dimensional space of possible measurements.

Even if you add a third input to the equations that cancels out of all three low-energy strengths, the surface does not grow. The output-side definition sees the surface, not the redundant symbol. Simplest single-scale SU(5) therefore has **2 parameters** and makes **1 prediction**.

In practice, you compute exact counts by sandwiching $r$ from both sides:

- **Upper bound on parameters (lower bound on predictions):** Show that all allowed outcomes either factor through $r$ smooth numbers, or satisfy $k = n - r$ independent smooth relations.
- **Lower bound on parameters (upper bound on predictions):** Show that the theory covers an open neighborhood in $r$ independent observable coordinates, or that its derivative matrix has rank $r$ at a regular point.

When the two bounds meet, the parameter count is fixed exactly.

## Four fairness properties

We proved in Lean that this definition obeys four basic fairness tests.

1. **Rewriting can't cheat.** Relabeling or reshuffling a theory's internal inputs never changes its outcome set, so the parameter count is unchanged. Changing observable coordinates smoothly (for instance, replacing an angle $\theta$ by $\sin^2\theta$) leaves the count unchanged too.
2. **Knobs can't hide.** Any smooth way of sweeping out the outcomes counts, including combinations the authors did not write down. Conversely, if the derivative matrix of the observables has rank $r$ at a regular point, the theory has at least $r$ parameters.
3. **Menus don't help.** Keeping a countable list of model variants does not raise the exact parameter count. Each variant is a countable union of low-dimensional patches, and a countable union of countable unions is still countable.
4. **A prediction is a real risk.** Whenever $r < n$, the allowed outcome set has **volume zero** in $\mathbb{R}^n$. Data drawn from any continuous distribution miss the theory with probability one. Landing on a zero-volume surface is genuine evidence; hitting a full-volume box is not.

## Finite precision: why every prediction shrinks the target

Real measurements are never infinitely sharp. Suppose each of the $n$ measured quantities lies inside a plausible prior range of half-width $\Delta$, and the experiment measures each quantity to precision $\varepsilon$.

Instead of a razor-thin surface, the experiment tests a thickened slab of radius $\varepsilon$ around the theory's allowed outcomes. For an $r$-parameter smooth family with bounded slope (Lipschitz constant $K$) on a dial box of radius $R$, the fraction of the prior box filled by this slab is bounded above by:

$$\frac{\text{Volume}(\text{slab inside prior box})}{\text{Volume}(\text{prior box})} \;\le\; 2^n \left(\frac{(K+2)R}{\Delta}\right)^r \left(\frac{\varepsilon}{\Delta}\right)^{n-r}.$$

Every genuine prediction adds another factor of $\varepsilon / \Delta$.

- For simplest SU(5) ($n = 3$, $r = 2$), the filled fraction shrinks linearly as $\varepsilon / \Delta$.
- For a theory with $4$ predictions ($n - r = 4$), the filled fraction shrinks as $(\varepsilon / \Delta)^4$.
- For a finite menu of $N$ separate models, the bound multiplies by $N$. A menu only erodes the evidence once its size $N$ grows as large as $(\Delta / \varepsilon)^{n-r}$.

As measurements sharpen ($\varepsilon \to 0$), every predictive theory's target shrinks to zero. A theory with $r = n$ fills a fixed chunk of the box no matter how precise the experiment becomes.

## Separating tested and future predictions

When an observable vector splits into $m$ already-measured quantities and $k$ unmeasured quantities, total predictions decompose unconditionally into **tested predictions** (computed on the $m$ measured coordinates alone) plus **future predictions** (the remaining predictions, bounded above by $k$). We apply this typed split across electroweak, flavor, seesaw, cosmology, and axion models so tested and future counts are never mixed.

This split also keeps empirical verdicts honest on classic flavor and unification textures:

- **Minimal $\mathrm{SU}(5)$ and leading-order Georgi–Jarlskog $45_H$ mass relations:** Minimal $\mathrm{SU}(5)$ and the leading-order Georgi–Jarlskog formula ($m_\mu = 3 m_s$, $m_e = m_d/3$, $m_\tau = m_b$) each have 3 parameters and 3 tested predictions on the six down-quark and charged-lepton masses (the exact tree-level Georgi–Jarlskog texture has 4 parameters and 2 predictions, forcing the double ratio below $8.38$). Against the FLAG 2024 / PDG 2024 light-quark mass ratio window ($m_s/m_d \in [17, 22]$, central value $\approx 20.0$) and $m_\mu/m_e \in [206, 207]$ ($\approx 206.77$), minimal $\mathrm{SU}(5)$ forces $m_\mu/m_e = m_s/m_d \le 22 < 206$, and the leading-order Georgi–Jarlskog formula forces $m_\mu/m_e = 9\,m_s/m_d \le 198 < 206$, so **both are in tension without threshold corrections**.
- **Standard Model internal ledger and isolated flavor formulas:** Inside the Standard Model itself, the bosonic, charged-fermion Yukawa, and CKM first-row sectors yield 17 parameters, 7 tested predictions (such as $\rho = 1$ and heavy-fermion Yukawa proportionality), and 6 future predictions (light-fermion Yukawas and Higgs self-coupling). Isolated three-observable flavor relations such as Gatto–Sartori–Tonin ($\sin^2\theta_C = m_d/m_s$) and Koide also pass their narrow tests, but they are single-sector formulas rather than complete beyond-the-Standard-Model extensions.

## Where to check

| Result | Lean file |
| --- | --- |
| Output-side definition, invariance, countable menus, and volume-zero theorem | [`Parameter.lean`](../lean/EverythingIsALie/Parameters/Parameter.lean) |
| Derivative-rank bounds, implicit-function sandwich, finite-precision $(\varepsilon/\Delta)^{n-r}$ bound, and typed tested-vs-future split | [`ParameterBridge.lean`](../lean/EverythingIsALie/Parameters/ParameterBridge.lean) |
| Worked SU(5) surface, two-zero $A_1$ exact locus (with DESI DR2 witness), and full-volume contrasts | [`CorePhysicsParameters.lean`](../lean/EverythingIsALie/Parameters/CorePhysicsParameters.lean) |
| Electroweak $\rho = 1$ vs. Higgs triplet, Higgs Yukawa and self-coupling, minimal $\mathrm{SU}(5)$ and leading-order Georgi–Jarlskog $45_H$ tension (FLAG/PDG 2024), and Koide | [`ElectroweakAndFlavorParameters.lean`](../lean/EverythingIsALie/Parameters/ElectroweakAndFlavorParameters.lean) |
| Full Standard Model bosonic, charged-fermion Yukawa, and CKM first-row tested-vs-future ledger | [`StandardModelFullParameterCount.lean`](../lean/EverythingIsALie/Parameters/StandardModelFullParameterCount.lean) |
| Quark Gatto–Sartori–Tonin relation, $\mathrm{SO}(10)$ $10_H$ vs. $10_H + 126_H$, two-$\nu_R$ seesaw, and 11-parameter UV Grimus–Lavoura $A_1$ seesaw | [`QuarkAndUVSeesawParameters.lean`](../lean/EverythingIsALie/Parameters/QuarkAndUVSeesawParameters.lean) |
| Starobinsky $R^2$ (with ACT DR6 $n_s$ caveat), chaotic $\phi^4$, QCD axion (fixed $E/N$, band, unconstrained ALP), and slow-roll tested-vs-future contrast | [`CosmologyAndAxionParameters.lean`](../lean/EverythingIsALie/Parameters/CosmologyAndAxionParameters.lean) |
| Multi-layer Occam's-razor predictivity compiler: multi-group bordism-filtered menu (360 models), automatic SSB/vacuum & general translator, Yukawa-coupled 2-loop RG, correlated $LDL^\top$ numerical layer, and binned Poisson deviance & illustrative response-matrix runs | [`FullOccamPredictivityCompilerMaster.lean`](../lean/EverythingIsALie/Occam/Runs/FullOccamPredictivityCompilerMaster.lean), [`MultiGroupOccamMenu.lean`](../lean/EverythingIsALie/Occam/Runs/MultiGroupOccamMenu.lean), [`SSBAndVacuumCompiler.lean`](../lean/EverythingIsALie/Translators/Models/SSBAndVacuumCompiler.lean), [`GeneralModelTranslator.lean`](../lean/EverythingIsALie/Translators/Models/GeneralModelTranslator.lean), [`AutomatedMultiGroupOccamRun.lean`](../lean/EverythingIsALie/Occam/Runs/AutomatedMultiGroupOccamRun.lean), [`YukawaCoupledTwoLoopRG.lean`](../lean/EverythingIsALie/Translators/Models/YukawaCoupledTwoLoopRG.lean), [`CorrelatedCovarianceData.lean`](../lean/EverythingIsALie/Data/CorrelatedCovarianceData.lean), [`NumericalLayerCertificates.lean`](../lean/EverythingIsALie/Likelihood/NumericalLayerCertificates.lean), [`CorrelatedNumericalOccamLayer.lean`](../lean/EverythingIsALie/Occam/Runs/CorrelatedNumericalOccamLayer.lean), [`DetectorBinnedLikelihood.lean`](../lean/EverythingIsALie/Likelihood/DetectorBinnedLikelihood.lean), [`DetectorBinnedDatasets.lean`](../lean/EverythingIsALie/Data/DetectorBinnedDatasets.lean), [`DetectorLevelOccamRun.lean`](../lean/EverythingIsALie/Occam/Runs/DetectorLevelOccamRun.lean), [`PublishedResponseMatrixData.lean`](../lean/EverythingIsALie/Data/PublishedResponseMatrixData.lean), [`PublishedResponseOccamRun.lean`](../lean/EverythingIsALie/Occam/Runs/PublishedResponseOccamRun.lean) |
