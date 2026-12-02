# Milawa Levels 8–11 rule premises

The Level 8–11 modules check the goal and premise projections of five Milawa
rules. They work with the eventual Milawa term and formula types through
syntax operations, structural equality, and `ProofList P fs`. That list
carries one witness of type `P f` for each formula in `fs`, in order.
A caller can supply baseline derivations, or indexed proof references whose
types identify the exact conclusions in one context. For the latter, the
caller checks each reference before constructing the list. The modules use
Lean's `Init` and have no dependency on an event reader or checker
installation.

## Source contracts

The source pin is ACL2 8.7 commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. Paths below are relative to
`books/projects/milawa`. [Upstream source][source] · [License notice](../../NOTICES/Milawa)

| Method | Source checker | Source low builder | Checked here |
| --- | --- | --- | --- |
| `RW.CCSTEP-LIST-BLDR` | Requires a nonempty, compatible list, exact root, and context-checked arities and traces. Child zero is the first step's residual when that step is unproved. The remaining children are exactly the last-occurrence deduplication of the forced goals. | Starts at the list head, using the residual proof or building the proof of the closed step. Then builds each preceding clause in turn and returns the original goal at the list tail. | Right-associated clause and split-hypbox goal projections, exact compatibility, ordered child fields, and constructive restoration of all forced proofs. Reuse of the residual yields a witness when it is already the exact original goal. [Checker][cccheck] · [Low builder][ccbuilder] · [Upstream guard soundness][ccsound] |
| `RW.COMPILE-TRACE` | Checks trace shape, arities, the supplied definitions and theorem context, the exact trace formula, and the ordered deduplicated forced-goal children. | Compiles the subtraces and uses the method-specific builder. Force steps select proofs of their exact formulas from the supplied forced proofs. | Exact forced-goal collection, conclusion and child match, and proof restoration with duplicates. [Checker and high builder][tracecheck] · [Low builder][tracebuilder] |
| `RW.WORLD-UREWRITE-LIST-BLDR` | Finds the first world with the given index. Recomputes the result using its named theory. Compares source clause, result clause, and the single residual child. | Uses supplied slow traces in slow mode, reconstructs them in fast mode, and passes the resulting trace list and residual proof to the clause builder. | First-match world and exact theory selection, clause and child comparisons against a recomputed result, and reuse of the premise for an unchanged ordered clause. [Checker][urcheck] · [Low builder][urbuilder] · [Fast result theorem][urfast] |
| `RW.CREWRITE-CLAUSE-PLAN-COMPILER` | Resolves the world and checks the plan's syntax, arities and correctness in that world. Fast plans check the computed result and forced goals. Slow plans compare the stored ccsteps to recomputation. Checks exact root and children in both cases. | Returns its one proof for a failed plan. Reconstructs ccsteps in fast mode and uses the stored steps in slow mode. | Slow-plan clause-prime and forced-goal comparisons, exact residual/forced child order, and the failed-plan identity witness. [Checker][plancheck] · [Fast and slow plan checks][planok] · [Low builder][planbuilder] |
| `TACTIC.COMPILE-SKELETON` | Checks the skeleton shape, arities, environment and each history step. Requires the root in the original goal vector and exact child conclusions for the current vector. | Walks backwards through history, invoking the compiler for each tactic. World-only steps pass through proofs. | Exact goal-vector boundary, named standalone tactic tags, and constructive reconstruction and root selection for world-only histories with unchanged ordered vectors. [Checker][skelcheck] · [Exported dispatch][skelexport] · [Low builder][skelbuilder] |

Source files used for the exact ordering and builder contracts:

| Source file | SHA-256 |
| --- | --- |
| `ACL2/rewrite/ccstep-check.lisp` | `4b04263f6f496d5cdb3dd102e767ced03604c82e3aef07695439399607e9e680` |
| `ACL2/rewrite/ccsteps.lisp` | `37b0448054184950d940c490d8c825509db34b9c5b45da8940d8917fdc246e18` |
| `ACL2/clauses/basic.lisp` | `48de9d928a56ba646ab05b0e314c4ea88d2dc2dbfa9744bb95e13588259e172b` |
| `ACL2/rewrite/traces/collect-forced-goals.lisp` | `e9b105196facfac901a9da9dfa05f37b1a51ca32b2d2d7c3bdddc20dc7fdfe9a` |
| `ACL2/rewrite/traces/trace-compiler.lisp` | `26bf04e29b25a4d27c10a22b7c70c4292ee1495a49747fcd42902fe0da0e2bb7` |
| `ACL2/rewrite/traces/trace-okp.lisp` | `eba67937bbe28189af4940ed0121773131b6159ef9f0349c4ed1ef666a95e354` |
| `ACL2/utilities/utilities.lisp` | `725b7c853fa333b3e9696a09d6cf003e96c1d8aef1abe352077379ac47f1e3cb` |
| `ACL2/tactics/worldp.lisp` | `35365551ce5e4e72e1550f8f161dde5e59b3c8eccec0276e70898bb09f6301bd` |
| `ACL2/tactics/rewrite-world.lisp` | `96a5bd4125488af598b257ebe6dcac1e00dcfe31b2923ab8c99ff230332bc473` |
| `ACL2/tactics/crewrite-world.lisp` | `ab18b45517f36d1b541803d65dc4e0fa3bfb4aad224893b52f1623ae31f90303` |
| `ACL2/tactics/compiler.lisp` | `6adf6485ef176ce5c310d8b890797a45245a131242ec81654309257d0bf60a15` |

## Interface for the baseline checker

Instantiate `ClauseSyntax.literal` with Milawa's term formula and
`ClauseSyntax.por` with its binary disjunction constructor. The projected
ccstep goal groups the todo clause and done clause separately. The result
moves the rewritten literal to the front of the done list. Compatibility
equates the previous step's original goal with the next step's residual in
the list's builder order. The first step can be closed, whether by a
contradiction trace or an obvious RHS. Every later step needs a residual.
The clause prime used by slow plans is the first step's RHS and done list
when that step is unproved. [Clause formula][clause] · [CCstep projections][ccproj] ·
[Exact compatibility][cccompat]

At a non-force trace node, the source merges subtrace obligations with a
right fold. Merging two nonempty lists reverses the tail of the left list
and places it before the left head and the whole right list. CCstep-level
collection instead appends the per-step lists in builder order. The source
keeps the last occurrence when deduplicating either result. The Lean
witness expands the compact children to each required occurrence, choosing
the first matching proof in the supplied proof list. Removing the optional
residual before this selection keeps the two proof roles separate even if
their formulas coincide. [Trace merge][merge] · [Trace collector][collect] ·
[CCstep collector][ccforced] · [Deduplication][dedup]

For full rule acceptance, the Level 8 port still needs raw trace and
hypbox decoding, trace validation and arity/environment checks including
definition/axiom and theorem membership. The normal and proved CCstep
builders still need their per-step derivations for IFF rewriting, obvious
terms and contradictions. The Lean compatibility relation is about exact
formula chaining. It grants no inference at an edge. The other Level 8
method still needs derivations for the trace methods, including definition-
backed ground evaluation and contextual rule lookup. [CCstep builders][ccbuilder] ·
[Trace step checks][traceok]

Levels 9 and 10 still need world validation and the fast/slow rewriting
theorems in the live context. A Level 9 recomputed result is an input to
the comparison function. That function does not certify where it came
from. Level 10 still needs recomputation and a proof of each progressing
plan. Level 11 still needs raw skeleton and environment checks, including
world update payloads, and the logical tactic compilers. The standalone
export omits the ACL2 host's two `SKIP` branches. No staged switch or full
source dispatcher equivalence follows from these modules. [World checks][world] ·
[Plan checks][planok] · [Exported tactics][skelexport]

## Verification

Use the repository's `lean-toolchain`. These modules and their test can be
checked independently of the rest of the Lake dependency graph.

```bash
set -e
proof_out=$(mktemp -d)
export LEAN_PATH="$proof_out"
for topic in RulePremises Level8 Level9 Level10 Level11; do
  for file in "Silmaril/Logic/Milawa/$topic/Defs.lean" \
      "Silmaril/Proofs/Logic/Milawa/$topic.lean" "Silmaril/Logic/Milawa/$topic/Thms.lean"; do
    if test -f "$file"; then
      dest="$proof_out/${file%.lean}.olean"
      mkdir -p "$(dirname "$dest")"
      lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o "$dest" "$file"
    fi
  done
done
lean --trust=0 -DautoImplicit=false -DwarningAsError=true tests/logic/milawa/RulePremises.lean
bash scripts/check-layout.sh
```

The test exercises the non-append trace merge, last-occurrence
deduplication, backwards CCstep order, two distinct same-formula proof
roles, first-match world selection, failed plans, and ordered world-only
history. It audits the resulting theorems' axiom dependencies.

[source]: https://github.com/acl2/acl2/tree/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa
[cccheck]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccstep-check.lisp#L79-L107
[ccbuilder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L1055-L1239
[ccsound]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccstep-check.lisp#L167-L252
[tracecheck]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-compiler.lisp#L335-L408
[tracebuilder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-compiler.lisp#L48-L202
[urcheck]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L316-L357
[urbuilder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L225-L249
[urfast]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L170-L192
[plancheck]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L848-L899
[planok]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L154-L232
[planbuilder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L273-L311
[skelcheck]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L696-L714
[skelexport]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L291-L361
[skelbuilder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L403-L451
[clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp#L51-L59
[ccproj]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L438-L515
[cccompat]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L982-L1050
[ccforced]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L573-L653
[merge]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/collect-forced-goals.lisp#L98-L110
[collect]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/collect-forced-goals.lisp#L243-L257
[dedup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L1606-L1618
[traceok]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-okp.lisp#L43-L81
[world]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/world-check.lisp#L310-L355
