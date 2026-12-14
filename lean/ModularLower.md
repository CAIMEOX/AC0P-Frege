# Reproducing the proof

## Build and inspect the theorem

Install [Elan](https://github.com/leanprover/elan) and Git. Start in the repository root. The [toolchain file](lean-toolchain) selects Lean 4.36.0-rc2. The [Lake manifest](lake-manifest.json) pins mathlib and its dependencies. Keep the manifest unchanged when reproducing the build.

```sh
cd lean
lake exe cache get
lake build
```

The first command inside `lean/` fetches the precompiled mathlib cache. The default build checks the proof and both audits. To see the statements and audit output again, run these commands from `lean/`.

```sh
lake env lean ModularLower.lean
lake env lean InstanceAudit.lean
```

- [ModularLower.lean](ModularLower.lean) prints the main definitions and rejects local axioms and unexpected axiom dependencies in ten project namespaces. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The pinned build checked 1,459 theorems, including private and generated lemmas.
- [InstanceAudit.lean](InstanceAudit.lean) combines the refutation bound with unsatisfiability, width at most three, at most $32N$ clauses and the occurrence of every counted variable. It prints the axiom dependencies of this combined theorem.

## What the proof checks

In [ModTree/Main.lean](ModTree/Main.lean), `ModTree.for_every_prime` chooses a prime $q \le 3$ different from $p$ before quantifying over depths and polynomial bounds in `ModTree.AtPrime`. The [graph](ModFrege/Ports.lean#L40) and [flow constraints](ModFrege/Graph.lean#L195) give $N = 3qb(b-1)/2$ Boolean variables. The formalization uses a unit charge at the first diagonal vertex.

[ModTree/Syntax.lean](ModTree/Syntax.lean) defines `Step`, `Valid` and `Refutes`. A refutation is an ordered list of formula trees ending in the empty disjunction. Earlier lines can be reused. Size $S$ counts all node occurrences across the written trees. Negation adds zero depth. Disjunction and modular tests each add one. [ModTree/Compile.lean](ModTree/Compile.lean) bounds the number of gates in the resulting shared network by $S$.

For $b \ge (10^{60})^{100}$ and depth at most $d \ge 1$, `ModTree.quantitative` proves

$$
b < \bigl(48(p-1)(\lfloor\log_2 S\rfloor+2)\bigr)^{100d}.
$$

`ModTree.exponential` gives an integer criterion for $2^r < S$. For fixed $d,c,k$, `ModTree.superpoly` gives a threshold beyond which every such refutation satisfies $S > c(N+2)^k$.

## Optional replay of the exported proof

After the build, run the following commands in Bash from `lean/`. The first two tools are `leanexport` and `leanchecker` in the selected Lean toolchain. The last command requires [Nanoda](https://github.com/ammkrn/nanoda_lib). The replay below was tested with version 0.4.17. Set `NANODA_BIN` to its executable if it is installed elsewhere.

```bash
set -euo pipefail
bin="$(lean --print-prefix)/bin"
export LEAN_NUM_THREADS=1
lake env "$bin/leanexport" ModTree.Main -- \
  ModTree.for_every_prime ModTree.superpoly ModTree.exponential \
  GUEWindow.superpoly GUEWindow.for_every_prime GUEWindow.exponential \
  | gzip -1 > .lake/proof.json.gz
gzip -dc .lake/proof.json.gz | "$bin/leanchecker" --from-export /dev/stdin
gzip -dc .lake/proof.json.gz | "${NANODA_BIN:-$bin/nanoda_bin}" nanoda-modular.json
```

The export contains the six named theorems and their transitive dependencies. In the pinned build, Lean reported `Lean default kernel accepts the solution` and Nanoda reported `Checked 63496 declarations with no errors`. The [Nanoda configuration](nanoda-modular.json) rejects axioms outside the same three-element list.
