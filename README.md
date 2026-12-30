# BRC-Lean

This companion to *On Binary Relation Constraints in PG-Schema* checks
implications between conjunctions of nine properties of a single binary
relation. For example, symmetry and transitivity force a loop at every
active endpoint. Acyclicity and non-transitivity together allow a shortcut.
The executable returns a concrete counterexample in the second case.

The library also checks type-relative implication on exact label graphs.
For a schema with overlapping edge types it proves small-certificate
criteria and the correctness of a reduction with required occurrence.
See [scope and assumptions](docs/correspondence.md#exact-label-results).

## Reproduce the results

Install [Elan](https://github.com/leanprover/elan) and put its binaries on
PATH. Use Bash, Python 3 and the system C toolchain on Linux. Elan installs
the version in [lean-toolchain](lean-toolchain) on first use. Lean 4.36.0
includes Std. There are no external Lake packages.

```sh
git clone https://github.com/domel/brc-lean.git
cd brc-lean
bash scripts/verify.sh
```

For a particular archived version, check out its recorded commit before
running the script. The [verification guide](docs/verification.md) explains
each command, the axiom audit and the release procedure.

## Use the library

Import [BRC.MainTheorems](BRC/MainTheorems.lean) or the umbrella module
`BRC`. The following example uses named fields to add requirements to
the declaration `accNtr`, which requires ACC and NTR.

```lean
import BRC
open BRC

#eval check accNtr antOnly
#eval counterexample accNtr antOnly
#eval properties.filter (minimum { accNtr with asm := true, irf := true }).has
#check certify
#check implication_correct
#check minimum_weight
```

The check returns false. The witness has pairs (2,1), (2,3), (3,0)
and (3,1) on zero-based vertices. The minimum contains ACC and NTR.
[Demo.lean](Demo.lean) shows how to match on the proof-carrying verdict
and prints one-based pairs for comparison with the article.

| Operation | Meaning |
| --- | --- |
| `finEvaluate`, `evaluate` | Boolean tests on a relation over Fin n or a complete vertex list |
| `models` | Supporting profiles in table order |
| `check`, `certify` | Boolean decision or a proof of validity / witnessed failure |
| `normalize` | First equivalent declaration in enumeration order |
| `minimum` | Canonical equivalent declaration with fewest required properties |

The flags in order are REF, SYM, TRA, IRF, ANS, ASM, ACC, NTR and ANT.
A false flag leaves the property unrestricted. REF covers both endpoints
and ignores isolated vertices. ACC forbids positive closed walks, including
loops. NTR needs an open two-step walk. ANT excludes every shortcut.
An empty relation on any carrier satisfies all properties except NTR.

There are 23 realizable profiles and 38 classes of declarations.
Of 512 declarations, 217 have no model, 177 admit only empty relations,
and 118 admit a nonempty relation. See [theorem correspondence](docs/correspondence.md)
and [initial audit](docs/audit.md). Use `typedCheck H C D` for implication under one label graph
`H : Edges (Fin n)`. Here each arc represents a permitted source and
target label pair. No other constraints are assumed. For overlapping
types the certificate theorems are mathematical specifications, not
an executable schema solver.

## Citation and license

See [CITATION.cff](CITATION.cff) for authorship and [LICENSE](LICENSE)
for the MIT terms. Until an archive identifier is assigned, cite the
repository and the exact commit used.
