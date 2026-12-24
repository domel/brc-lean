# Baseline and implementation plan

The supplied article and Lean directories had no Git metadata. The Lean remote
advertised no refs. The baseline for the patches is the local source snapshot
before editing, excluding Lake output. No AGENTS.md was present. The specification
is main.tex, including Appendices A to C. The supplied verification.tex was a
draft insertion, not part of the compiled manuscript.

Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), bundled Std,
no external packages. The original scripts/verify.sh passed the library build,
regressions, executable and 82 axiom reports across 13 source files after
adding the Elan bin directory to PATH.

Semantics and Evaluation cover Table 1 and positive reachability.
Declarations defines implication independently. Profiles and Witnesses prove
the general upper bound and the finite converse. Implication and Tightness
already certify optional counterexamples and the sharp bound. Classification
proves the counts. Normalization selects the first matching key, with no
cardinality guarantee. The nine definitions agree with the manuscript.
The padded four-element carrier differs from the displayed endpoints in
Table 13 only by isolated vertices (holds_pad). A canonical equivalent
declaration need not be a subset as in the timing experiment.

Plan: retain these proofs, add a dependent verdict, minimum-cardinality
normalization and a public theorem index. Extend regressions and the audit,
replace the stale STATUS link and draft insertions, separate copied journal
files from the software, then check a clean build before editing the paper.
Schema matching, schema satisfiability and external benchmarks are out of scope.
