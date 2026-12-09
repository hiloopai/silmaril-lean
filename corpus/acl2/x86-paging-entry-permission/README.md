# PAGING-ENTRY-NO-PAGE-FAULT-P source event identity

The PML4 parent supplies `X86ISA::PAGING-ENTRY-NO-PAGE-FAULT-P/15`
as an explicit call. `events.json` pins its defining event in the
ACL2 8.7 x86isa source at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`). That is the commit of the
existing dependency inventory.

- **Book:** `books/projects/x86isa/machine/paging.lisp`, with SHA-256
  `b1f702f54316d8211051ec21d4e7086cfdd04054272e8a90f8eca3f3235d08c1`.
- **Defining event:** a `define` form at lines 886-1512, which
  includes its `///` section. It has 15 formals; `X86` is the only
  stobj. Its `:prepwork` holds the non-local
  `PAGING-ENTRY-NO-PAGE-FAULT-P-DID-FAULT?` `define` at lines 972-1121.
- **Other recorded events:** the remaining immediate callees defined in
  the same book (`PAGE-FAULT-ERR-NO`, `PAGE-FAULT-EXCEPTION`,
  `PAGE-PRESENT`, `PAGE-SIZE`, `PAGE-READ-WRITE`,
  `PAGE-USER-SUPERVISOR`, `PAGE-EXECUTE-DISABLE`).

For each event the record keeps its line span and the SHA-256 of its
text. It also keeps the formals with their `:type` specifications,
the `define` options, the `:guard` and `:returns` text, and the
surface operators of its logical body.

## What the checker verifies

`check_paging_entry_permission.py` checks the record against the
existing pinned inventories and the Lean sources:

- each event's arity and stobj formal against
  `x86-dependencies/step-closure.json`, and that none of the events
  is recursive;
- the target's 15 immediate calls, of which eight are defined in this
  book, and its 125-declaration transitive closure;
- the formal-to-actual binding at the pinned PML4 call site in
  `x86-pml4-walk/acl2-8.7.json`;
- the 15-argument entry for this call in the
  `Pml4EntryFields.operations` table;
- that every Lean theorem cited as support exists.

With `--checkout`, it rereads the source book and regenerates the
event records. A one-character change to the book or a shifted line
span fails the check.

## Existing support and gaps

| Immediate call | Lean support |
| --- | --- |
| `PAGE-PRESENT` | `Pml4Marking.present_equation` (pinned source) |
| `PAGE-READ-WRITE`, `PAGE-USER-SUPERVISOR`, `PAGE-EXECUTE-DISABLE` | `Pml4EntryFields` page equations (pinned source) |
| `LOGHEAD$INLINE`, `PART-SELECT-LOW-HIGH$INLINE`, `NOT` | Standard translated-body equations |
| `CONS`, `EQUAL`, `IF` | Translated primitives |
| `BINARY-LOGAND` | Lean definition only; no translated-body equation is cited |
| `PAGE-SIZE`, `PAGE-FAULT-ERR-NO`, `PAGE-FAULT-EXCEPTION`, `PAGING-ENTRY-NO-PAGE-FAULT-P-DID-FAULT?` | None |

`PAGE-FAULT-EXCEPTION` reads `FAULT` and writes `!FAULT` of the X86
stobj.

The event needs these source-language and admission features. None
is checked here, and no ACL2 front end in this repository supports
them:

- `define` with `:prepwork`, `:guard`, `:returns` and a `///` section;
- `:type` formal declarations, including `(member :r :w :x)`;
- the read-time evaluation `#.*max-linear-address-size*`;
- `b*` with `when` binders, `mbe` (the logic branch is the logical
  definition), `the`, `part-select`, `logand` and `mv`;
- guard verification.

The repository's evaluator works on translated bodies exported from a
certified world. This function's translated body is not in the
repository: the inventory keeps only its `body_sha256`.

Nothing here translates, admits, guard-verifies or evaluates the event,
and nothing replays the closure. No external step binding changes; all
six external top-level step bindings remain open.

## Reproduce

```sh
python3 -I tools/acl2-x86isa/check_paging_entry_permission.py
python3 -I tools/acl2-x86isa/check_paging_entry_permission.py --checkout "$ACL2_CHECKOUT"
```

The second command expects an ACL2 checkout at the pinned commit. For
example, this fetches only the pinned commit:

```sh
git init acl2 && cd acl2 && git remote add origin https://github.com/acl2/acl2.git
git fetch --depth 1 --filter=blob:none origin bc6f4f49e81a0711214a8d91f0d06e0e084d2204
git checkout FETCH_HEAD -- books/projects/x86isa/machine/paging.lisp
```
