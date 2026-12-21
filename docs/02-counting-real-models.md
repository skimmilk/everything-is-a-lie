# Counting real models

Genuinely predictive models beyond the Standard Model do exist. Yet among the 108 beyond-the-Standard-Model extensions in our compiled multi-sector catalog, every one has either already failed a measurement or makes only future predictions.

The Standard Model's own tested relations ($\rho = 1$, fermion Yukawa proportionality) are internal to the Standard Model, and single-sector flavor textures such as Gatto–Sartori–Tonin ($\sin^2\theta_C = m_d/m_s$) and Koide are isolated three-observable formulas rather than complete beyond-the-Standard-Model extensions.

Every extension in the compiled catalog falls into one of three buckets: it makes zero predictions, its tested prediction is already ruled out, or its predictions wait on future experiments.

## Tested versus future predictions

A prediction only becomes a test once experiments measure the constrained quantity well enough to rule the theory out. Throughout this project, we report two numbers separately and never add them together:

- **Tested predictions:** constraints on quantities that current data already measure sharply.
- **Future predictions:** constraints on quantities that remain unmeasured or only partly bounded today.

| Model | Dials | Measurable quantities | Tested predictions | Future predictions | Status |
| --- | :-: | :-: | :-: | :-: | --- |
| Simplest SU(5) unification (one scale) | 2 | 3 force strengths | **1** | 0 | **Ruled out** by measured force strengths. |
| Two-zero $A_1$ and $A_2$ neutrino patterns | 5 | 9 neutrino properties | 0 | **4** | **Nearly excluded by cosmology** ($\Lambda$CDM); double-beta decay ($m_{\beta\beta} = 0$) is the clean test. |
| Starobinsky $R^2$ inflation | 2 | 3 CMB features | 0 | **1** | **Future prediction** ($r = 3(1 - n_s)^2$, awaits LiteBIRD and CMB-S4); $n_s$ is in $2$–$3\sigma$ tension with ACT DR6. |
| QCD axion (laboratory band) | 1 | 2 lab quantities | 0 | **1** | **Not yet tested.** Mass and photon coupling are locked. |
| Unconstrained Majorana neutrinos | 9 | 9 neutrino properties | 0 | 0 | **Fits anything** in the physical region. |
| Standard Model gauge sector | 3 | 3 force strengths | 0 | 0 | **Fits anything** in the measured coupling box. |

## Simplest SU(5) unification: 1 tested prediction, ruled out

Simplest one-scale SU(5) predicts a single relation among the three Standard Model force strengths at the $Z$-boson mass: $\alpha_{\mathrm{em}}^{-1}$, $\sin^2\theta_W$, and $\alpha_s^{-1}$.

Using the output-side definition on the physical region of positive couplings, we proved three facts:

- The allowed outcomes have exact parameter count **2** and prediction count **1**.
- The allowed surface has volume zero in the three-dimensional space of measured force strengths.
- Every point on that surface misses the Particle Data Group 2024 measurement box.

The three forces do not meet at a single energy without extra particles or threshold corrections. Adding split heavy multiplets can restore unification, but the new mass scales consume the tested prediction.

## The two-zero $A_1$ and $A_2$ neutrino patterns: 4 future predictions

A general model of three Majorana neutrinos has nine low-energy measurable properties: three masses ($m_1, m_2, m_3$), three mixing angles ($\theta_{12}, \theta_{23}, \theta_{13}$), one Dirac phase ($\delta$), and two Majorana phases ($\alpha_{21}, \alpha_{31}$).

The Frampton–Glashow–Marfatia $A_1$ pattern sets two entries of the symmetric neutrino mass matrix to zero ($M_{ee} = 0$ and $M_{e\mu} = 0$). Each complex zero imposes two real equations, leaving four real constraints on nine observables.

We proved that on the open physical interior, those four equations are smooth and everywhere independent. The allowed locus has:

- **5 parameters** and **4 predictions**, with volume zero in nine-dimensional observable space;
- a proved sharp mass window $0.00369 < m_1 < 0.00838\;\mathrm{eV}$ and $0.0631 < \sum m_\nu < 0.0724\;\mathrm{eV}$ across NuFIT 6.0 oscillation bounds, with an explicit machine-checked witness at $\sum m_\nu \approx 0.0640\;\mathrm{eV}$ inside the DESI DR2 surviving sliver ($0.0631$–$0.0642\;\mathrm{eV}$) under $\Lambda$CDM, while the $0.0671\;\mathrm{eV}$ witness is excluded.

Why are all four predictions listed as **future**? Today, experiments measure five combinations tightly: the two mass-squared differences and the three mixing angles. Those five numbers fix the five dials of $A_1$. The four predictions therefore fix the **four quantities not yet measured**: the absolute neutrino mass scale ($m_1$) and the three CP and Majorana phases ($\delta, \alpha_{21}, \alpha_{31}$).

Two sharp, testable consequences follow directly from those four constraints:

1. **No neutrinoless double-beta decay at leading order.** Because $M_{ee} = 0$, the effective decay mass $m_{\beta\beta} = |M_{ee}|$ vanishes identically. Any positive detection at LEGEND-1000 or nEXO rules out $A_1$ and its partner $A_2$.
2. **A narrow neutrino mass sum.** Under NuFIT 6.0 normal-ordering oscillation bounds, Lean proves both the wider $M_{ee} = 0$ window ($0.0594$–$0.0727\;\mathrm{eV}$) and the sharper two-zero $A_1$ window: $0.00369 < m_1 < 0.00838\;\mathrm{eV}$ and **$0.0631 < \sum m_\nu < 0.0724\;\mathrm{eV}$**. Combined with DESI DR2 + CMB (`arXiv:2503.14744`, $\sum m_\nu < 0.0642\;\mathrm{eV}$ at $95\%$ CL in $\Lambda$CDM), Lean proves DESI DR2 cuts strictly more than $88\%$ ($82/93$) of $A_1$'s window, leaving only **$0.0631$–$0.0642\;\mathrm{eV}$**. That sliver contains our checked $0.0640\;\mathrm{eV}$ witness and excludes the $0.0671\;\mathrm{eV}$ witness. Because that bound assumes $\Lambda$CDM, double-beta decay is the clean model-independent test.

We also checked every neighboring pattern in this family:

- Among all $\binom{6}{2} = 15$ two-zero symmetric Majorana patterns, only $A_1$ ($M_{ee} = M_{e\mu} = 0$) and its $(\mu, \tau)$-rotated partner $A_2$ ($M_{ee} = M_{e\tau} = 0$) survive normal-ordering oscillation data plus Planck ($\sum m_\nu < 0.120\;\mathrm{eV}$). Both force $M_{ee} = 0$.
- The exact global $\mu \leftrightarrow \tau$ diffeomorphism ($\theta_{23} \mapsto \pi/2 - \theta_{23}$, $\delta \mapsto \delta + \pi$) maps $A_2$ onto $A_1$ in nine-dimensional observable space. By coordinate invariance, $A_2$ also has exact output-side **5 parameters**, **4 future predictions**, volume zero, and $m_{\beta\beta} = 0$. Across NuFIT 6.0 bounds, Lean proves the sharp $A_2$ window $0.00331 < m_1 < 0.00808\;\mathrm{eV}$ and **$0.0625 < \sum m_\nu < 0.0716\;\mathrm{eV}$**, with DESI DR2 removing strictly more than $81\%$ ($74/91$) and leaving $(0.0625, 0.0642)\;\mathrm{eV}$ (containing the checked $0.0640\;\mathrm{eV}$ witness). Together, both surviving two-zero textures ($A_1 \cup A_2$) are squeezed into $(0.0625, 0.0642)\;\mathrm{eV}$ with $m_{\beta\beta} = 0$.
- All $\binom{6}{3} = 20$ three-zero patterns are ruled out by current oscillation data.

## Starobinsky $R^2$ inflation: 1 future prediction

Inflation models make predictions for three measured or target features of the cosmic microwave background (CMB): the ripple amplitude $A_s$, the spectral tilt $n_s$, and the tensor-to-scalar ratio $r$ (primordial gravitational waves).

Starobinsky inflation adds a quadratic curvature term $R^2$ to Einstein's gravity. Treating both the inflaton mass scale and the number of e-folds $N_e$ as free dials gives **2 parameters** for **3 observables**, leaving **1 prediction**:

$$r = 3(1 - n_s)^2.$$

Current data measure $A_s$ and $n_s$, and place only an upper bound on $r$ (below $0.036$). However, ACT DR6 combined with Planck, lensing, and DESI BAO (2025, `arXiv:2503.14452`) gives $n_s = 0.9743 \pm 0.0034$. Starobinsky inflation yields $n_s = 1 - 2/N_e = 0.9636$ at $N_e = 55$ (about $3\sigma$ low) and $0.9667$ at $N_e = 60$ (over $2\sigma$ low). Reaching $2\sigma$ ($0.9675$) needs $N_e \ge 61.5$, and matching the central value needs $N_e \approx 78$, which strains standard reheating.

The tensor-to-scalar relation $r = 3(1 - n_s)^2$ remains a **future prediction**, carrying that $n_s$ caveat. If LiteBIRD measures $r \le 0.002$, it rules out Starobinsky inflation for all $N_e \le 77$ ($n_s \le 0.974$). If CMB-S4 measures $r \le 0.001$, it rules out the Starobinsky curve across the entire observed tilt band $n_s \le 0.979$ (where $3(1 - n_s)^2 \ge 0.00132$).

By contrast, simple quartic inflation ($\lambda \phi^4$) makes predictions for $n_s$ and $r$ that are already ruled out by Planck, BICEP/Keck, and ACT data.

## The QCD axion: 1 future prediction, with one caveat

The QCD axion is a dark-matter candidate that also addresses why the strong nuclear force appears to respect charge-parity symmetry.

In laboratory searches, the axion's mass $m_a$ and its coupling to photons $g_{a\gamma\gamma}$ both scale inversely with a single decay constant $f_a$. That gives **1 dial** for **2 laboratory quantities**, leaving **1 future prediction**: $m_a$ and $g_{a\gamma\gamma}$ must lie on a narrow band.

One caveat matters for honest counting. The axion also predicts that the strong CP angle vanishes ($\bar{\theta} = 0$). Whether that counts as an extra tested prediction depends on a naturalness assumption:

- **Without a naturalness assumption:** $\bar{\theta}$ is just a number measured near zero, so the QCD axion makes **0 tested predictions** and **1 future prediction** (the $m_a$–$g_{a\gamma\gamma}$ relation).
- **With a naturalness assumption:** treating $\bar{\theta} \approx 0$ as an unexplained fact that the axion predicts adds a tested prediction, contingent on that assumption.

An unconstrained axion-like particle (ALP) breaks the link between mass, photon coupling, dark-matter abundance, and $\bar{\theta}$. It has 4 dials for 4 observables and makes **0 predictions**.

## Unconstrained contrasts

To verify that our definition separates predicting from fitting, we proved explicit zero-prediction contrasts:

- **Unconstrained Majorana neutrinos** fill an open region of $\mathbb{R}^9$ with positive volume. Parameter count: **9**. Predictions: **0**.
- **The Standard Model gauge sector** fills the entire PDG 2024 coupling box with positive volume. Parameter count: **3**. Predictions: **0**.
- **Minimal quark-sector textures** such as the six-zero Fritzsch matrix do make tested predictions, and measured CKM mixing (specifically $|V_{cb}|$) rules them out.

## The whole-catalog picture

Every model we have checked so far conforms to the same empirical pattern:

- Some models make **zero predictions** and fit any value inside their box.
- Some models make **tested predictions** (simplest SU(5), minimal Yukawa unification, quartic inflation, three-zero neutrino patterns, Fritzsch quark textures), and **data rule them all out**.
- A few models make **future predictions** ($A_1/A_2$ neutrinos, Starobinsky inflation, the QCD axion) and await upcoming measurements.

Among the 108 beyond-the-Standard-Model extensions in our compiled multi-sector catalog, none has yet passed a tested prediction on already-measured quantities. We proved this across every extension in the catalog, and packaged our checked sectors into a certified model menu with exact independent-sector composition.

## Where to check

| Result | Lean file |
| --- | --- |
| Exact output-side counts for $A_1$ neutrinos (including DESI DR2 witness), simplest SU(5), and full-volume contrasts | [`CorePhysicsParameters.lean`](../lean/EverythingIsALie/Foundations/Parameters/CorePhysicsParameters.lean) |
| Exact output-side count, $\mu \leftrightarrow \tau$ diffeomorphism, and DESI DR2 witness for $A_2$ neutrinos | [`TwoZeroA2Parameters.lean`](../lean/EverythingIsALie/Foundations/Parameters/TwoZeroA2Parameters.lean) |
| Certified model menu with exact independent-sector composition | [`PredictivityCompiler.lean`](../lean/EverythingIsALie/Foundations/Translators/PredictivityCompiler.lean) |
| Sharp two-zero $A_1$ and $A_2$ mass windows ($(0.0631, 0.0724)$ and $(0.0625, 0.0716)\;\mathrm{eV}$) and DESI DR2 cuts ($> 88\%$ and $> 81\%$) | [`A1SharpMassBound.lean`](../lean/EverythingIsALie/Foundations/Parameters/A1SharpMassBound.lean), [`A2SharpMassBound.lean`](../lean/EverythingIsALie/Foundations/Parameters/A2SharpMassBound.lean) |
| Starobinsky inflation, quartic inflation, QCD axion, and ALP counts | [`CosmoAndAxionJacobianRank.lean`](../lean/EverythingIsALie/Gauge/Predictivity/CosmoAndAxionJacobianRank.lean) |
| DESI DR2 window squeeze and future-closure bounds for $A_1/A_2$ and Starobinsky | [`FutureTestabilityOfPredictiveModels.lean`](../lean/EverythingIsALie/Gauge/Predictivity/FutureTestabilityOfPredictiveModels.lean) |
| Classification of all 15 two-zero Majorana neutrino patterns under NuFIT 6.0 and DESI | [`TwoZeroDESIClassification.lean`](../lean/EverythingIsALie/Gauge/Predictivity/TwoZeroDESIClassification.lean) |
| Exclusion of all 20 three-zero Majorana neutrino patterns | [`ThreeZeroTextureNoGo.lean`](../lean/EverythingIsALie/Gauge/Predictivity/ThreeZeroTextureNoGo.lean) |
| Gauge unification, Yukawa unification, and quark-sector Fritzsch tests | [`SMAndGUTJacobianRank.lean`](../lean/EverythingIsALie/Gauge/Predictivity/SMAndGUTJacobianRank.lean), [`CKMAndQuarkJacobianRank.lean`](../lean/EverythingIsALie/Gauge/Predictivity/CKMAndQuarkJacobianRank.lean) |
