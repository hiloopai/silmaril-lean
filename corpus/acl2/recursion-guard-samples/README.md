# ACL2 8.7 verified guards of a list recursion

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
It used the existing `export_bit_selection.export` driver.

## The samples

`tests/logic/acl2/recursion-guard-samples.lsp` admits two definitions with
the same body:

```lisp
(if (endp x) 'nil (cons (car x) (f (cdr x))))
```

- `SIL-COPY`, with guard `(TRUE-LISTP X)` and `:verify-guards t`, is
  admitted with measure `(ACL2-COUNT X)` and is `:common-lisp-compliant`.
- `SIL-COPY-WEAK`, with guard `(LISTP X)` and `:verify-guards nil`, is
  admitted as `:ideal`. ACL2 then rejects `(verify-guards sil-copy-weak)`,
  and the function stays `:ideal`.

The export records, for each definition:
- formals, measure, guard and translated body;
- symbol class;
- ACL2's guard conjecture after `:limited` simplification.

For `SIL-COPY` that conjecture has three clauses:
- the ENDP guard;
- the CAR and CDR guards on the CONSP branch;
- the recursive call's guard `(TRUE-LISTP (CDR X))`.

For `SIL-COPY-WEAK` it has one clause,
`(LISTP X) ∧ ¬(ENDP X) → (LISTP (CDR X))`, which ACL2 cannot prove.

The export also records the guards and logical bodies of ENDP, CAR, CDR,
TRUE-LISTP and LISTP.

The fixture is pinned by SHA-256
`51600f0b64aa655da0b4004727a5a34c486a65cf8f36b403b9a1481e48230819`.
Two exports were byte-identical.

## What the Lean side proves

`Translated/RecursiveGuards` connects the guard layer to recursive
admission:

- `SelfCall` states the two model assumptions for a definition's own symbol:
  - its guard is the definition's guard;
  - it is interpreted by the admitted total function.
- `guarded_agrees`: verified guards give guarded execution equal to the
  admitted value. That execution runs the body once: each recursive call is
  checked against the definition's own guard and answered by the admitted
  function.
- `nested_agrees`: the same agreement at any argument list whose self-call
  guard check succeeds, such as a checked recursive call's arguments.

A fully recursive guarded semantics, running the body again at each
recursive call, is not defined, and agreement with it is not proved. It
would follow by induction on the admitted measure.

For the samples (`RecursiveGuards/Upstream`):

- **Admission:** `SIL-COPY` is admitted by the existing recursive admission,
  `copyTotal`. That uses `Translated.Recursive.lowerBody`, the CDR
  certificate for ACL2-COUNT and `OrdinalAdmission`.
- **Equation:** the checked translated body, with the self-call answered by
  `copyTotal`, equals `copyTotal` (`copy_equation`).
- **Guard verification:** `copy_verified` checks the guard obligations along
  both branches.
- **Agreement:** from a proper list, guarded execution of the body (run once)
  returns the admitted value (`copy_guarded`). The same holds at any argument
  passing SIL-COPY's guard check (`copy_nested`).
- **Recursive obligation:** at `(1 . 2)` the ENDP, CAR and CDR guards hold,
  but the recursive call's `(TRUE-LISTP (CDR X))` check fails, so the body's
  obligation is false (`copy_recursive_obligation`).
- **ACL2's clauses:** all three guard clauses for SIL-COPY hold at every
  argument under the same interpretation (`copy_clauses`).
- **Rejection:** for `SIL-COPY-WEAK`, `(1 . 2)` satisfies `(LISTP X)`, but
  its obligations fail and `Verified` is false. ACL2's own guard clause is
  false at that point too (`weak_rejected`, `weak_clause`).

## Guarded recursion over the admitted activations

### Activations

`Recursive/Activation` names the recursive calls that the admitted
interpretation evaluates. `Body.Activates env body next` says `next` is a
call on the taken branches of `body`: every call predicate the body
satisfies holds of `next`. `Body.callsSatisfy_iff` proves the converse, so
these are exactly the calls `Body.CallsSatisfy` quantifies over, which are
the calls `Body.evalWith` evaluates.

`Block.Activates` and `Block.Reaches` lift this to a block's call states and
their reflexive-transitive closure. There is no second evaluator or trace
structure.

Two generic theorems:
- **`reaches_guarded`:** guard closure by induction. If each guarded call's
  body sends the guard to its activations, every activation reached from a
  guarded call is guarded.
- **`activates_wellFounded`:** no chain of activations is infinite, by the
  existing termination witness.

### SIL-COPY

- **`copy_step`:** a guarded activation sends `(TRUE-LISTP X)` to its
  activation on `(cdr x)`. It is derived from the checked guard obligation
  (`copy_verified`), not assumed.
- **`copy_activations`:** from a guarded initial call, every activation of
  the admitted recursion is guarded. At each activation, guarded execution
  of the body, run once with its recursive call answered by `copyTotal`,
  returns the admitted value: that activation's admitted interpretation.
  No fully recursive guarded execution semantics is defined.
- **`copy_activations_wf`:** no chain of SIL-COPY activations is infinite.
- **`weak_activation_unguarded`:** at `(1 . 2)`, which satisfies
  `(LISTP X)`, SIL-COPY-WEAK's own lowered body activates the call on `2`,
  and `2` does not satisfy `(LISTP X)`.

### The guard bridge

`Translated.Recursive.lowerBodyWith_guards` states that a successful
lowering whose checked guard obligation holds satisfies `MemberGuard G` at
every recursive call on the taken branches. `MemberGuard G` is the source
guard table's guard of the member's own symbol at the call's arguments.

Only the profile laws are assumed. They give the truth of IF tests
(`oldTermWith_sound`) and the values of call arguments (`oldArgsWith_sound`).
No member law is needed, and no closure over descendant calls is assumed.

For SIL-COPY:
- `member_guard_iff`: that guard is the activation guard.
- `copy_step_bridge` and `copy_closed_bridge`: they derive the one-step
  premise and guard closure from the bridge and `copy_verified`, without the
  per-definition `copy_step`. `copy_step` is kept.

Model assumptions:

- ENDP, CAR, CDR, CONSP, NOT, EQ, LISTP and TRUE-LISTP are supplied object
  functions.
  - The guards of ENDP, CAR and CDR are ACL2's exported guards
    (`guard_table`).
  - TRUE-LISTP and LISTP satisfy ACL2's exported bodies (`callee_bodies`).
  - ENDP is `(not (consp x))`, as its exported body `(ATOM X)` gives. The
    pinned BINARY-APPEND export checks that chain.
- SIL-COPY's symbol is guarded by its guard and interpreted by `copyTotal`
  (`copyCall`).
- SIL-COPY-WEAK's symbol is also interpreted by `copyTotal`. The rejection
  does not depend on that value.

Not covered:
- mutual recursion;
- arithmetic in recursive bodies: `lowerBody` lowers only CONS contexts, so a
  count such as `(+ 1 (f (cdr x)))` needs an extension;
- recursive functions of more than one argument.

## The source equation from generic lowering soundness

`Translated.Recursive.lowerBodyWith_sound` states that a successful
lowering, run with a member semantics `recur`, evaluates to the checked
source's value. It holds under the profile `Laws` and the `MemberLaw`, and
assumes no termination.

`copy_equation_generic` derives SIL-COPY's source equation from that theorem with:
- the profile laws for its interpretation;
- the member law, with `recur` set to the admitted interpretation;
- admission's own unfolding (`Terminates.interpret_unfold`).

The per-definition correspondence proof is not used.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`, then run:

```sh
python3 -B tests/logic/acl2/export_recursion_guards.py "$work/acl2" "$work/recursion-guards.json"
cmp "$work/recursion-guards.json" corpus/acl2/recursion-guard-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_recursion_guards.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.RecursiveGuards.Upstream.Tests
```
