# ACL2 8.7 proper-list count: a recursive result in a BINARY-+ context

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
It used the existing `export_bit_selection.export` driver.

## The samples

`tests/logic/acl2/recursion-count-samples.lsp` admits `SIL-COUNT` with guard
`(TRUE-LISTP X)` and `:verify-guards t`:

```lisp
(if (endp x) '0 (binary-+ '1 (sil-count (cdr x))))
```

ACL2 uses the measure `(ACL2-COUNT X)` and verifies the guard, so the
function is `:common-lisp-compliant`. Its guard conjecture has four clauses:

- the ENDP guard;
- the CDR guard;
- the recursive call's guard `(TRUE-LISTP (CDR X))`;
- `(ACL2-NUMBERP (SIL-COUNT (CDR X)))`, BINARY-+'s guard at the recursive
  result.

ACL2 rejects two more definitions, and the export records their outcomes:

| Definition | Body | ACL2's error |
| --- | --- | --- |
| `SIL-COUNT-STUCK` | `(+ 1 (sil-count-stuck x))` | no measure: X does not decrease |
| `SIL-COUNT-NESTED` | `(+ 1 (sil-count-nested (sil-count-nested (cdr x))))` | the measure conjecture failed |

The fixture is pinned by SHA-256
`fc7dc69dff55017c2e24dfed8dd298fc8aef9b675800b153c3c681847df0d266`.
Two exports were byte-identical.

The rejected events have no ACL2 translation. The generator quotes their
integers and writes their binary `+` as BINARY-+.

## The gap and the change

`Translated.Recursive.lowerBody` lowers over the empty old signature. It has
no integer literals and no BINARY-+ context, so it rejects SIL-COUNT's body
(`existing_lowering_rejects`).

The recursive IR does not need to change:
- `Recursive.Body.apply` already takes any pure old-signature context.
- The termination certificate checks every argument body on the branch path.

The lowering is shared. In `Translated.Recursive`:
- `Profile` fixes the old signature, whether quoted integers lower, and an
  optional BINARY-+ symbol.
- `oldTermWith`, `oldArgsWith` and `lowerBodyWith` keep the original case
  order and add the two profile cases:
  - a quoted integer is `.int` when the profile allows integers;
  - a BINARY-+ call is `.app plus` as an old term and, in a body, the context
    `.app plus [□, □]`, like CONS. This comes before the old-term fallback, so
    a BINARY-+ call of two old terms is also a context.

The original names `oldTerm`, `oldArgs` and `lowerBody` are wrappers at the
pure CDR-recursive profile, which has no integers and no BINARY-+.
`Translated/Recursive/Thms` pins the behaviour:
- the pure profile still rejects quoted integers and BINARY-+ calls;
- a profile with them accepts them, with BINARY-+ as a body context.

`Translated/RecursiveArith` is the profile over `oldSignature`, which
declares only BINARY-+.

## What the Lean side proves

- **Admission:** SIL-COUNT is admitted through the new lowering, the existing
  CDR certificate and `OrdinalAdmission`, as `countTotal`. The old model
  interprets `plus` as `Object.binaryAdd` (`plus_law`).
- **Source equation:** `count_equation`.
- **Integer results:** `countTotal_integer` shows the admitted count always
  returns an integer.
- **Guard verification:** `count_verified` checks the guard obligations along
  both branches, including BINARY-+'s guard at the recursive result.
- **Agreement:** `count_guarded` and `count_nested` reuse
  `RecursiveGuards.guarded_agrees` and `nested_agrees`. As there, guarded
  execution runs the body once: the recursive call is checked against the
  guard and answered by `countTotal`. A fully recursive guarded semantics is
  not defined or proved.
- **ACL2's clauses:** all four hold at every argument (`count_clauses`).
- **Rejections:**
  - SIL-COUNT-STUCK lowers, but no certificate accepts it
    (`stuck_rejected`): its recursive call passes X, and no CDR fact covers
    that (`stuck_call_rejected`).
  - SIL-COUNT-NESTED does not lower, because a recursive call argument must be
    an old term (`nested_rejected`).

## The source equation from generic lowering soundness

`Translated.Recursive.lowerBodyWith_sound` states that a successful
lowering, run with a member semantics `recur`, evaluates to the checked
source's value. It holds under the profile `Laws` and the `MemberLaw`, and
assumes no termination.

`count_equation_generic` derives SIL-COUNT's source equation from that theorem with:
- the profile laws for its interpretation;
- the member law, with `recur` set to the admitted interpretation;
- admission's own unfolding (`Terminates.interpret_unfold`).

The per-definition correspondence proof is not used.

## Guard closure over the admitted activations

SIL-COUNT's recursive call sits in a BINARY-+ context.

- **`count_step_bridge`:** the one-step premise, from
  `Translated.Recursive.lowerBodyWith_guards`, `count_verified` and the
  profile laws. `member_guard_iff` identifies the source guard of the member
  SIL-COUNT with TRUE-LISTP of an activation's argument.
- **`count_activations`:** from a guarded initial call, every activation of
  the admitted recursion is guarded. Closure is proved by
  `Recursive.Block.reaches_guarded`, not assumed. At each activation,
  guarded execution of the body, run once, returns the admitted value: that
  activation's admitted interpretation. No fully recursive guarded execution
  semantics is defined.
- **`count_activations_wf`:** no chain of SIL-COUNT activations is infinite.

## Model assumptions

- The old model interprets `plus` as `Object.binaryAdd`.
- ENDP, CDR, CONSP, NOT, EQ, TRUE-LISTP and ACL2-NUMBERP are supplied object
  functions.
  - The BINARY-+ guard matches ACL2's exported guard (`binaryAdd_guard`).
  - ENDP is `(not (consp x))`, as for the existing lowering.
- SIL-COUNT's symbol is guarded by its guard and interpreted by `countTotal`
  (`countCall`).
- The interpretations of SIL-COUNT-STUCK and SIL-COUNT-NESTED do not matter:
  their rejections are about lowering and certificates.

## Not covered

- Arithmetic other than BINARY-+. The profile adds only quoted integers and
  BINARY-+; any other arithmetic call still does not lower.
- A generic lowering soundness theorem: the source equation is proved per
  definition, as for TRUE-LISTP, BINARY-APPEND and SIL-COPY.
- A global proof that the pure-profile wrappers equal the previous
  definitions on every input. Lean cannot generate equation lemmas for these
  overlapping dependent matches; the previous definitions had the same
  limitation. Preservation rests on three things:
  - the case-by-case construction;
  - the pinning theorems in `Translated/Recursive/Thms`;
  - the TRUE-LISTP, BINARY-APPEND and SIL-COPY regression modules,
    re-elaborated from source.
- Mutual recursion, and recursion on more than one argument.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`, then run:

```sh
python3 -B tests/logic/acl2/export_recursion_count.py "$work/acl2" "$work/recursion-count.json"
cmp "$work/recursion-count.json" corpus/acl2/recursion-count-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_recursion_count.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.RecursiveArith.Upstream.Tests
```
