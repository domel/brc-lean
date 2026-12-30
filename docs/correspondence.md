# Correspondence with the manuscript

The numbering follows the supplied `main.pdf`. The identifiers in parentheses
are LaTeX labels from `main.tex`. All Lean declarations are in namespace `BRC`.

| Manuscript location | Lean result |
| --- | --- |
| Table 1, property semantics (`tab:syntax`) | `Holds`, `Active`, `Walk`, `Sat`. Positive walks permit repeated vertices, including cycles of length one. `holds_pad` proves invariance when isolated vertices are added. |
| Proposition 4.4 and Appendix A.1 (`the:contradictory`) | `ref_irf_empty`, `ref_asm_empty`, `ref_ant_empty`, `ref_acc_empty`, `sym_asm_empty`, `sym_acc_empty`, `ntr_iff`. |
| Proposition 4.5 and Appendix A.2 (`the:indistinguishable`) | `asm_iff`, `acc_asm`, `tra_irf_acc`, `ant_irf`, `sym_ans_tra`, `sym_tra_ref`. |
| Theorem 4.6 in §4.8 (`prop:profiles`) | `nonempty_admissible` derives the Boolean condition from semantic dependencies. `admissible_checked` checks all 512 assignments and `nonempty_profile_split` gives 7, 5 and 10. `profile_mem` includes the empty relation separately. `profiles_length`, `profiles_nodup`, `profile_realized_finite` and `profile_realized_fin4` establish the exact characterization. |
| Appendix B, Table 12 (`tab:profile-witnesses`) | `witnesses` contains the rows in manuscript order with zero-based indices. `witness_profile` proves every row, including negative entries. |
| §4.8, model inclusion and tight counterexample bound (`equiv`) | `implication_models`, `implication_fin4`, `implication_correct`, `counterexample_sound`, `counterexample_complete`, `returned_vertex_bound` and `tight_four_vertices`. The lower bound applies to the number of active vertices on any carrier. |
| Algorithm 1 and Corollary 4.7 (`alg:abstractClasses`, `cor:class-count`) | `models_eq_iff_equivalent`, `mem_classKeys`, `classKeys_nodup`, `class_count`, `inconsistent_count`, `emptyOnly_count` and `nonempty_count`. Semantic membership in each counted population is proved by the three `mem_*Declarations` theorems. |
| §§4.5–4.6, property checks on one endpoint relation | `evaluate_correct` proves correctness of the Lean reference tests for all nine properties on any enumerated finite carrier. `close_correct` connects the executable recurrence to positive walks. |

The artifact also proves that the canonical declaration preserves satisfaction
(`normalize_sat`), identifies equivalence classes
(`normalize_eq_iff_equivalent`), and is idempotent
(`normalize_idempotent`). `normalize_selects_first` fixes the representation
rule. The class computation uses the full supporting-profile key of Algorithm 1.
Appendix B's per-class closure and size table and the manuscript's empirical
experiments are outside this artifact's claims. The reference evaluator takes
the endpoint relation as input. The exact-label extension below treats the structural projections explicitly.

## Additional results

| Article | Declaration (namespace BRC) | Source |
| --- | --- | --- |
| §4.9 and Appendix D, general profile bound | `profile_characterization`, `census` | [MainTheorems](../BRC/MainTheorems.lean) |
| §4.9, certified decision | `Verdict`, `certify` | [MainTheorems](../BRC/MainTheorems.lean) |
| §4.9, global minimum | `minimum_key`, `minimum_weight`, `minimum_sat`, `minimum_idempotent`, `minimum_eq_iff` | [MainTheorems](../BRC/MainTheorems.lean) |
| Lemma 5.9, deletion of pairs | `downward_iff`, `Walk.mono` | [Subrelations](../BRC/Subrelations.lean) |

The general record model, the original Walk reduction, the exchange construction
and the external implementations are outside the verified fragment.
The 118 count follows from Corollary 4.7 and is checked directly.
The global minimum can introduce a different property, unlike the subset
search in §6.8. For example, IRF and ANS together reduce to ASM.

## Exact-label results

- [Typed](../BRC/Typed.lean) proves both directions of the profile
  filter in §4.8 and `typedCheck_correct` for every finite label graph.
  Labels in strict mode are prefiltered for node coverage. For an empty
  label set the empty carrier still realizes the empty relation.
  `ring_realized` and `ring_lower_bound` show that the shortest violation
  of acyclicity needs k vertices on a directed ring of k labels for k ≥ 1.
- [Occurrence](../BRC/Occurrence.lean) connects a single projection to
  homomorphisms via `single_projection`. For §5.4, `occurrence_reduction`
  proves equivalence for lists of uniform-sign clauses, including monotone
  3-CNF on finite variables. The schema uses label A (false), B (true),
  and physical labels g and signed literals. The forward construction
  covers both node labels and every edge (`assignment_covered`). Soundness
  uses only the required reciprocal pair and thus also applies to loose
  matching after dropping unrelated labels. `projection_cover` checks
  simultaneous projections without assuming disjoint triples.
- [Certificates](../BRC/Certificates.lean) proves `feasible_iff` for
  declarations and required occurrences. A list enumerates the types.
  `countermodel_iff` uses the premise as the selected declaration and
  excludes ACC only from the conclusion. `impossible_conclusion` reduces
  unsatisfiability to implication. `slot_bound` and
  `projectionBits_injective` bound each projection guess by 9s bits for
  s types. The paper derives the running times and complexity classes.
  Machine encodings, polynomial overhead, and the source problem's
  NP-completeness are not formalized.
