# Beyond four dimensions

Extra spatial dimensions impose much tighter algebraic constraints on symmetries than four dimensions do. Yet compactifying a higher-dimensional theory back to four dimensions always re-introduces geometric dials or discrete choices.

We formalized three classic higher-dimensional mechanisms: five-dimensional orbifold symmetry breaking, six-dimensional anomaly cancellation, and the ten-dimensional Green–Schwarz constraint.

## Five-dimensional orbifold symmetry breaking

An **orbifold** is a compact space folded by a discrete symmetry, leaving fixed boundary walls called branes. In Kawamura's five-dimensional $\mathrm{SU}(5)$ orbifold model, the fifth dimension is folded as $S^1 / (\mathbb{Z}_2 \times \mathbb{Z}_2')$.

The two reflection symmetries act on the five-dimensional fundamental representation of $\mathrm{SU}(5)$ by two parity matrices:

- $P = \mathrm{diag}(+1, +1, +1, +1, +1)$ preserves full $\mathrm{SU}(5)$ at one boundary.
- $P' = \mathrm{diag}(-1, -1, -1, +1, +1)$ breaks $\mathrm{SU}(5)$ down to the Standard Model symmetry at the other boundary.

We proved two exact algebraic projection theorems for this folding:

1. **Doublet–triplet splitting:** A Higgs vector $v$ in the $\mathbf{5}$ of $\mathrm{SU}(5)$ survives as a massless mode ($P' v = v$) if and only if its three color-triplet entries vanish. The electroweak doublet entries remain completely free.
2. **Exact gauge breaking:** An adjoint $\mathfrak{su}(5)$ matrix $X$ survives as a massless gauge boson ($P' X P' = X$) if and only if all $12$ off-diagonal leptoquark entries vanish. Imposing tracelessness leaves exactly $8 + 3 + 1 = 12$ massless generators—the Standard Model algebra—while the remaining $12$ leptoquarks gain mass at the compactification scale.

Does this geometric symmetry breaking avoid new parameters? No.

Universal shifts to all three inverse gauge couplings leave the one-loop unification ratio $B = 218/115$ unchanged. Matching the measured Standard Model force strengths therefore still requires at least the compactification scale $M_c = 1/R$ and non-universal gauge kinetic terms localized on the symmetry-breaking brane. Moving the symmetry breaking into a fifth dimension replaces Higgs potential knobs with geometric and brane knobs.

## Six-dimensional anomaly cancellation

In six dimensions, chiral gauge and gravitational anomalies are governed by an 8-form anomaly polynomial $I_8$. Even pure gravity has an irreducible $\mathrm{tr}\,R^4$ anomaly that restricts the total number of particle multiplets.

In six-dimensional $\mathcal{N}=(1,0)$ supergravity with $n_H$ hypermultiplets, $n_V$ vector multiplets, and $n_T$ tensor multiplets, cancelling the irreducible gravitational anomaly requires:

$$n_H - n_V + 29\,n_T = 273.$$

We proved several immediate consequences of this linear Diophantine constraint:

- **Zero-tensor floor ($n_T = 0$):** Every consistent spectrum obeys $n_H = n_V + 273 \ge 273$. Even with no gauge symmetry at all ($n_V = 0$), gravity demands at least $273$ neutral hypermultiplets.
- **K3 compactifications ($n_T = 1$):** Standard heterotic compactifications on a K3 surface satisfy the gravitational condition $n_H - n_V = 244$. We checked real anomaly-free K3 spectra: the $(24, 0)$ $E_7 \times E_8$ embedding ($10 \times (\mathbf{56}, \mathbf{1}) + 65$ neutral, $n_V = 381, n_H = 625$), the symmetric $(12, 12)$ $E_7 \times E_7$ embedding ($4 \times (\mathbf{56}, \mathbf{1}) + 4 \times (\mathbf{1}, \mathbf{56}) + 62$ neutral, $n_V = 266, n_H = 510$), and the $(18, 6)$ $E_7 \times E_7$ embedding ($7 \times (\mathbf{56}, \mathbf{1}) + 1 \times (\mathbf{1}, \mathbf{56}) + 62$ neutral, $n_V = 266, n_H = 510$).
- **Spectrum-computed Green–Schwarz factorization:** Evaluating the Alvarez-Gaumé–Witten 8-form anomaly polynomial $I_8$ directly from the $E_7$ and $E_8$ quartic trace identities ($\mathrm{Tr}_{\mathrm{adj}}\,F^4 = \frac{1}{6}(\mathrm{Tr}_{\mathbf{56}}\,F^2)^2$, $\mathrm{Tr}_{\mathbf{56}}\,F^4 = \frac{1}{24}(\mathrm{Tr}_{\mathbf{56}}\,F^2)^2$ for $E_7$, and $\mathrm{Tr}_{\mathrm{adj}}\,F^4 = \frac{1}{100}(\mathrm{Tr}_{\mathrm{adj}}\,F^2)^2$ for $E_8$) proves $I_8 = \frac{1}{4}(r_2 - f_1 - f_2)(r_2 - 6 f_1 + 6 f_2)$ for $(24, 0)$ $E_7 \times E_8$ and $I_8 = \frac{1}{4}(r_2 - f_1 - f_2)(r_2 - m f_1 + m f_2)$ for the $(12 + 2m, 12 - 2m)$ $E_7 \times E_7$ family.

## The ten-dimensional Green–Schwarz dimension-496 constraint

In ten-dimensional $\mathcal{N}=1$ supergravity coupled to Yang–Mills theory, anomalies are encoded in a 12-form polynomial $I_{12}$. Cancelling the irreducible $\mathrm{tr}\,R^6$ gravitational anomaly fixes the dimension of the gauge group to a single number:

$$\dim(G) = 496.$$

Cancelling the remaining gauge and mixed anomalies via the Green–Schwarz mechanism requires $I_{12} = X_4 \wedge X_8$, which also locks the rank to $16$ and the dual Coxeter number of every simple factor to $h^\vee = 30$.

Using an exhaustive classification over all compact simple Lie algebras ($A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8$), we proved:

- **Unique simple group:** $\mathrm{SO}(32)$ (type $D_{16}$) is the **only** compact simple Lie algebra of dimension $496$.
- **Unique symmetric pair:** $E_8$ is the **only** compact simple Lie algebra of dimension $248$, so $E_8 \times E_8$ is the unique pair of equal simple factors with dimension $496$.
- **Exhaustive semisimple list:** Across all finite lists of compact simple Lie algebras with $h^\vee = 30$ and total dimension $496$, the only solutions are $\mathrm{SO}(32)$ and $E_8 \times E_8$.
- **Direct quartic matrix check:** Computing the fourth-order adjoint trace of $\mathfrak{so}(2n)$ directly shows that the irreducible $\mathrm{tr}\,F^4$ term cancels if and only if $2n = 32$, singling out $\mathrm{SO}(32)$ from matrix algebra alone.
- **Exact factorization:** For both $\mathrm{SO}(32)$ and $E_8 \times E_8$, the sixth-order trace identity $\mathrm{Tr}_{\mathrm{adj}}\,F^6 = \frac{1}{48}\,\mathrm{Tr}_{\mathrm{adj}}\,F^2\,\mathrm{Tr}_{\mathrm{adj}}\,F^4 - \frac{1}{14400}(\mathrm{Tr}_{\mathrm{adj}}\,F^2)^3$ holds identically, yielding $I_{12} = X_4 \wedge X_8$.
- **Abelian contrast:** Perturbatively, $\mathrm{U}(1)^{496}$ and $E_8 \times \mathrm{U}(1)^{248}$ also satisfy the dimension-496 count, though they lack the non-Abelian string realizations.

Ten-dimensional anomaly cancellation is remarkably rigid—fixing the entire symmetry algebra to two non-Abelian choices. Yet reaching four dimensions requires compactifying six extra dimensions. That step either leaves continuous geometric, dilaton, and Wilson-line moduli (continuous dials) or stabilizes them with discrete fluxes chosen from an exponentially large landscape.

## Where to check

| Result | Lean file |
| --- | --- |
| 5D Kawamura orbifold projection, 6D anomaly bounds, and 10D dimension-496 classification | [`HigherDimAndGreenSchwarz.lean`](../lean/EverythingIsALie/Gauge/StandardModel/HigherDimAndGreenSchwarz.lean) |
| Direct matrix-algebra proof that quartic anomaly cancellation selects $\mathrm{SO}(32)$ | [`SO32GreenSchwarzQuartic.lean`](../lean/EverythingIsALie/Lie/Anomalies/SO32GreenSchwarzQuartic.lean) |
