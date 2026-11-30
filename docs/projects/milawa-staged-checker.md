# Milawa staged checker replacement in Lean

The opt-in Lean library checks VERIFY and SWITCH against a frozen declaration
profile. The preservation theorem uses the supported Level 1 checker from
[#5721][level1] as the fixed baseline. Its 11 of 12 standalone rules are
described in the [Level 1 guide](milawa.md). This slice checks two genuine
predecessor VERIFYs from the pinned public prefix, an authored installation of
a constant-NIL checker, and a separate `BUILD.COMMUTE-OR` branch. The upstream
4,612-event first transition is a source reconstruction. [Reference contract][contract]

## State and soundness

`State.initial` starts with `LOGIC.PROOFP` and an empty theorem list. The
profile fixes the arities, axioms, primitive evaluation setting, object
lowering and checker implementations. VERIFY decodes the announced formula and
appeal, requires exact object equality with the appeal's second field, checks
the statement's arities, and runs the active checker. After acceptance it
records the exact formula object, preserving an existing entry on duplicates.
The label is used for reporting. SWITCH requires a valid registered name at
arity four and exact structural theorem membership of the generated formula.
The formula must decode back to the generated Lean syntax. Primitive and
reflection names are reserved. `switch_authorized` proves the exact
membership and the change to the active name, with the theorem list
preserved. The axioms and all function assignments are fixed by the profile. [Standalone VERIFY][verify-source] · [Fidelity constructor and SWITCH][switch-source]

`BaselineDerivable ctx f` means there is a Level 1 appeal whose exact typed
conclusion is `f` and which the fixed checker accepts in `ctx`. In particular,
`LOGIC.PROVABLEP` refers to the baseline after every switch. The frozen
interpretation uses the following object operations for calls in the fidelity
formula.

| Object call | Frozen interpretation |
| --- | --- |
| `LOGIC.APPEALP(X)` | True when the supported appeal decoder succeeds on `X`. |
| `candidate(X, AXIOMS, THMS, ATBL)` | Lowers the appeal and all three context arguments and runs the same named checker as VERIFY. |
| `LOGIC.CONCLUSION(X)` | Returns the original second field. The codec proves that successful appeal lowering gives the corresponding typed conclusion. |
| `LOGIC.PROVABLEP(F, AXIOMS, THMS, ATBL)` | True when the decoded formula and context have a Level 1 proof witness. This is a classical existence test in the Lean semantics. |

`fidelity_sound` instantiates the four variables of the exact formula with
the supplied objects. Decoding an appeal rules out its first NIL case.
Acceptance by the named checker rules out the second. The last disjunct,
through conclusion lowering and `provable_reflection`, yields the baseline
witness. `baseline_valid` uses `Appeal.check_sound` to turn a baseline witness
into validity under every valuation in the fixed interpretation when the
context is valid. The interpretation uses the existing compatible primitive
semantics. [Source witness and `LOGIC.PROVABLEP`][provable-source]

`initial_invariant`, `step_invariant` and `run_invariant` establish that the
active checker yields baseline witnesses and that every recorded theorem
lowers to a formula valid in the fixed interpretation. The externally supplied
hypothesis for a run from the initial state is validity of the frozen axioms
in that interpretation. VERIFY uses the old active checker's baseline
witness and validity of the input context to extend the theorem list. SWITCH
uses the previously established validity of the exact fidelity theorem to
establish soundness of the new active checker.

## Checked coverage

- The pinned 2,622-byte inline prefix has two predecessor VERIFYs. The opt-in
  driver verifies their provenance and checks the original decoded appeals in
  staged state, with an empty initial theorem list and the three initial
  axioms used by the appeals. The second event uses the first theorem.
  [Input pins](../../tools/milawa/sources.json)
- The authored transition verifies the exact fidelity formula for
  `SLICE.REJECTING-PROOFP` with a Level 1 appeal using the separate defining
  equation for its constant NIL result. Lean proves both frozen axioms valid.
  SWITCH succeeds after VERIFY, preserves the theorem list, and changes the
  verdict of a subsequent ordinary VERIFY. Omitting the fidelity VERIFY,
  presenting fidelity only as an axiom, using the fidelity label on another
  statement, supplying a valid altered claim, mismatching the conclusion,
  and claiming fidelity via an unavailable THEOREM all fail to authorize a
  switch. The guards also reject invalid names, unregistered names and
  wrong arities. [Lean fixtures](../../tests/milawa/Staged.lean)
- The separate `SLICE.COMMUTE-OR-PROOFP` checker expands the pinned
  `BUILD.COMMUTE-OR` rule to a baseline CUT with `¬A ∨ A` from the
  propositional schema. An appeal with one premise `A ∨ B`, no extras and
  exact result `B ∨ A` uses that expansion. Other methods go through Level 1
  checking. Lean proves that every successful expanded check has a baseline
  witness of the original conclusion. The reference control is rejected by
  the baseline and accepted by the branch checker in a direct comparison.
  The installation fixture uses the constant-NIL candidate exclusively. The pinned Level 2
  dispatcher has 26 additional branches and a Level 1 fallback, so this is
  one of 26. This corrects the 25 listed in [#5687][initial-pr].
  [Level 2 dispatcher][level2] · [Original derivation][commute]
- The reconstructed tail contributes the literal fidelity formula and SWITCH
  tuple as shape tests. The control proof is the one used by the source
  reconstruction. The staged reader accepts inline VERIFY and SWITCH,
  including compact labels scoped to the inline list. It rejects DEFINE,
  SKOLEM, FINISH, EVAL, proof path arguments, unsupported appeals at VERIFY,
  malformed commands, and other event kinds. The historical downstream event
  stream and the reconstructed first-switch proof remain external.
  [Inline exporter][export] · [Tail and control reference][contract]

## Prerequisites for the reconstructed first transition

The pinned [file manifest][manifest] contains three stage indexes, 421 DEFINE
proof-list files and 4,189 VERIFY proof files. It has 4,613 rows and covers
1,767,012,182 bytes, with SHA-256
`e319c8c7d3b694265af045a53677f179e843fd412f7c32f5d641d050ae9bc499`.
The [joined stream][contract] has one SKOLEM, 421 DEFINEs, 4,189 VERIFYs and one
SWITCH. The fidelity VERIFY and SWITCH are events 4,611 and 4,612. The
28,999-byte fidelity proof has SHA-256
`94113ba55a2b4af07445de8c2e53e3f1a2ee082e5a16cb7fa9d0ea4899215448`.
The hashes bind external inputs. Lean proof acceptance comes from the
checker and its kernel-checked soundness theorem.

1. Extend the reader to ingest the pinned standalone records with external
   proof paths and independent compact reference scopes for each file, or
   check a correspondence for a pinned inline conversion. Preserve the
   command order and exact raw formulas and appeal objects.
2. Establish the full initial context, including all 56 axioms and the
   ordinal equations, and add the remaining baseline INDUCTION rule in its
   separate follow-up. The present restricted appeal predicate and baseline
   proof relation need correspondence with the enlarged source definitions.
3. Formalize DEFINE and SKOLEM as checked context extensions. Check translated
   syntax, arities, scope, freshness, protected definitions and the exact
   termination obligations under the preceding state. Prove that the admitted
   object equations and Skolem witness specifications hold in the model.
   The frozen model assumes validity of its initial theory and uses an
   existential interpretation of PROVABLEP. It has no termination proof or
   evaluator linkage for source-admitted bodies.
4. Link the admitted `LEVEL2.PROOFP` body to execution and validate all 26
   genuine branches and the fallback. Check the ordered prefix in Lean,
   including the actual fidelity proof under the preceding checker, then
   run SWITCH and compare the successor-only control and the omission
   negative. Upstream ACL2 generation, SBCL replay, and digest checks are
   input and conformance evidence for this work. [Standalone admissions][admit] · [Generator handoff][install]

## Reproduce

Run from the checkout with its pinned Lean toolchain.

```sh
lake build --wfail SilmarilMilawa
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Staged.lean
python3 -I tools/milawa/replay.py
bash scripts/check-layout.sh
```

The Lean suites print the axiom dependencies of the public baseline and
staged theorems, the staged codec and the fixture's model proof. The allowed
dependencies are `propext`, `Classical.choice` and `Quot.sound`. The driver
downloads only the pinned simplified checker source and public prefix mirror.
See the [Level 1 guide](milawa.md#reproduce) for offline inputs.

[level1]: https://github.com/hiloopai/silmaril-lean/pull/5721/commits/08ed63c2c994a892cef58f7402ee549d7b8160bd
[initial-pr]: https://github.com/hiloopai/silmaril-lean/pull/5687
[contract]: https://github.com/hiloopai/silmaril-lean/blob/3c32f035337e055ba24a0327b8a4f9ee8a9e6644/docs/projects/milawa-first-switch.md
[manifest]: https://github.com/hiloopai/silmaril-lean/blob/3c32f035337e055ba24a0327b8a4f9ee8a9e6644/tools/milawa-bootstrap/reference.tsv
[verify-source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1759-L1776
[switch-source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1648-L1682
[provable-source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L985-L1001
[level2]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level2.lisp#L43-L77
[commute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L42-L47
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/jitawa/export.lisp#L52-L102
[admit]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1777-L1851
[install]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/core.lisp#L1460-L1550
