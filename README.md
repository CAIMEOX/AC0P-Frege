# Lower bounds for bounded-depth Frege with modular counting

[Lean theorem](lean/ModTree/Main.lean) · [Reproduction guide](lean/ModularLower.md)

For every prime $p$, one explicit family of unsatisfiable CNFs of width at most three works at every fixed depth $d \ge 1$. In the syntactic $\mathsf{AC}^0[p]$-Frege system defined in [ModTree/Syntax.lean](lean/ModTree/Syntax.lean), refuting these formulas on $N$ variables requires size

$$
S \ge \exp\!\left(\Omega_{p,d}\!\left(N^{1/(200d)}\right)\right).
$$

The formulas encode a flow problem on graphs of maximum degree three. Each edge carries a label modulo $q$, where $q \in \{2,3\}$ differs from $p$. The vertex constraints require a total charge of one, but every edge contributes opposite charges at its two endpoints.

## Check the proof

With [Elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
cd lean
lake exe cache get
lake build
```

Start with `ModTree.for_every_prime` and the definition of `ModTree.AtPrime` in [Main.lean](lean/ModTree/Main.lean). The [reproduction guide](lean/ModularLower.md) gives the exact integer bound, the axiom checks and the optional kernel replay.
