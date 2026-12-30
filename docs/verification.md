# Verification and archival guide

## Clean reproduction

Use a fresh checkout on Linux with Elan on PATH, Bash, Python 3 and a C
compiler and linker. No Mathlib checkout, database, network service or CSV
export is needed once the toolchain is installed. Allow several GiB of RAM
for kernel reduction in Profiles.lean. Run from the repository root.

```sh
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake build
lake env lean Regression.lean
lake exe brc-demo
lake env lean Audit.lean
bash scripts/verify.sh
```

The last command repeats the preceding checks and validates the audit.
The tested x86_64 Linux binary reports Lean 4.36.0, commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Lake and Std ship with this
toolchain. The manifest contains no dependency packages.

The 23 regression examples cover empty carriers, empty relations on
nonempty carriers, isolated vertices, loops, target-only vertices,
cycles, vacuity, inconsistency, witnesses, normal forms and typed implication. The demo
reports a valid implication, then a failure with pairs (3,2), (3,4),
(4,1), (4,2), then ACC as the minimum for ACC ASM IRF.

## Why the checks suffice

A finite carrier admits a complete list, possibly empty. The proof of
evaluate_correct requires coverage. An incomplete list can miss violations.
The declarative Implies quantifies over all finite carriers and Prop-valued
relations. It makes no reference to check or the witness table.

For any relation, profile_mem follows from the dependencies and a check of
Boolean assignments. Each distinct row has a verified witness. Thus testing
inclusion of supporting profiles suffices. The lower bound reasons directly
about at most three active endpoints. It never assumes a fixed test carrier.
The constructive data in Verdict are executable. Lean erases proofs at run time.

Class keys are duplicate-free lists in a fixed order. The membership lemmas
identify their semantic populations. EmptyOnly includes satisfiability so
an inconsistent declaration cannot qualify vacuously. The minimum search
starts at normalize, visits all declarations with that key and replaces
its candidate only on a strict decrease in the number of true flags.
The initial candidate and traversal order depend only on the key, so ties
are deterministic. This objective does not measure evaluation time.

## Trust boundary

Audit.lean issues #print axioms for every public library theorem and
certify. The clean build reported the following transitive dependencies.

| Dependencies | Declarations |
| --- | ---: |
| none | 20 |
| propext | 15 |
| propext, Quot.sound | 20 |
| propext, Classical.choice, Quot.sound | 57 |

The 112 entries comprise 111 theorems and one executable definition.
The script rejects extra assumptions, duplicate entries and missing output.
The kernel checks ordinary proof terms, including reductions by decide
and decide +kernel. No native_decide or project axioms are used. The
standard principles above give propositional extensionality, quotient
soundness and classical choice. The compiler, runtime, shell, Python
report parser, demo formatting and transcription from the paper are
outside the mathematical proofs. CI repeats local verification.

## Release checklist

1. Review the diff, the MIT notice and the three creators in CITATION.cff
   and .zenodo.json. Confirm the software version and release date with
   the authors. Neither has been assigned in this snapshot.
2. Run the clean checks above and retain the log and exact commit hash.
   Confirm that the workflow passed for that commit.
3. Before releasing, enable the repository in Zenodo and review its import
   settings. Create an approved version tag and GitHub release only when
   ready to deposit. Alternatively upload a source archive of the checked
   commit manually. Avoid duplicate deposits.
4. Verify the deposited files, metadata and version DOI. Use the version
   DOI in the paper and citation metadata. Record any subsequent metadata
   changes separately from the verified release. No DOI is assumed here.
