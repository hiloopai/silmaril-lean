# Lean validation of the typed disjunction transport

This slice consumes the **two original live `typed-or-dag-v1` packets**, not an output of the Python comparator, a reparse of solver pretty-printing, or a list of asserted atom equalities. It is limited to the pinned writable-global `read_g` later VC query. It is independent of the native proof replay lane.

Build and replay the Lean validator (paths `disabled` and `enabled` name the original native DAG files):

```sh
lake build --wfail +tests.cerberus.BmcTypedOr
lake env lean -DwarningAsError=true --run tools/cerberus-bmc/TypedOrCheck.lean \
  "$disabled" "$enabled"
```

The observed packet SHA-256 values are `fe6f07af6fe5a3375cfb4afc94b64b03dfac93a96d6025f733d8906b94a523a7` (proof disabled) and `67f931f46a556dc31c1170c394a68098450533615587dc87860271d8398a3e81` (proof enabled). No native DAG assets are bundled here. The small synthetic regression constructs both packets and exercises dropped/replaced children, tracker and assertion mutations, and the mode header. The tooling additionally ran the validator against both real replay pairs and the real-packet mutations: same-spelling wrong accessor ordinal, well-typed wrong PNVI recognizer, wrong Boolean tracker, dropped/replaced child, opaque node and invalid reference.

## What is checked

The Lean decoder validates the strict packet grammar, the datatype declaration manifest (including constructor/accessor roles and sorts), builtin and UF type profiles, backward references, reachable terms, and the tracker/wrapper join. For every reference it constructs an expanded structural key retaining the result sort, declaration/profile and ordered typed children. The check compares the full datatype manifests and **all 1,316 assertion slots**, including the tracking implication. The effective tracking constant must also match independently. At slots 94, 96, 103, 109, 141, 143, 147, 151 and 153 the two immediate Boolean child lists must differ as lists but be `List.Perm`. Other positions use exact structural equality. Reordering or replacing a datatype constructor/recognizer/accessor is not an `or` permutation. There is no opaque fallback for unsupported node shapes. The packet reader and per-node expansion weight are bounded.

`TypedOr.validate_sound` is kernel-checked. Given acceptance, both decoded packets have identical datatype manifests and tracking terms, and under **every shared valuation of the complete typed subterms** the conjunction of the ordered assertions and tracker evaluates identically. The proof of the Boolean step is `List.Perm.any_eq`; queue transport is pointwise in position. This abstracts unchanged and disjunct terms into their values, not into untyped names. It does not require an axiom saying that Z3 simplified the query correctly or that its proof is valid. Actual file validation was run with the Lean evaluator; no theorem asserting that external file contents were kernel-reduced is included.

## Remaining live boundary

The Lean checker validates the syntax, types, and arrangement **reported** by the native observer; it does not authenticate the OCaml/Z3 extraction. In particular the proof-enabled packet came from a standalone capture, not from the invocation that emitted the separately observed Z3 proof. Matching input, flags and solver version is not an identity proof. The next seam is to retain that same live ordered queue and effective tracking handle immediately before the original later check in the proof-emitting invocation, recheck them by in-context AST identity after it, and only then emit the packet together with the native proof/selected node from that check. Validate that co-captured packet against the proof-disabled one, without adding a solver check or transferring IDs across contexts. No proof rules or UNSAT results are checked in this slice.
