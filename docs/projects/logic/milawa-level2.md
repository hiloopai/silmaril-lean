# Milawa Level 2

Import `Silmaril.Logic.Milawa.Level2.Thms` for the typed checker and its
refinement of [Level 1](milawa-level1.md). An appeal uses the shared Level 1
type. `Level1.Method.ofName` keeps a Level 2 method's name in
`Method.unsupported` for Level 2 to dispatch.

## Source and clauses

The reference is ACL2 8.7 at commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
The 26 added cases below are in `LEVEL2.STEP-OKP` order. Each recognizer
requires the exact method tag, NIL extras, exactly the listed ordered child
conclusions, and a common structural substitution for all formula variables.
The three expansion recognizers additionally arity-check the supplied formula
`B`. Other methods fall back to the Level 1 dispatcher. The recursive checker
checks every child. [Dispatcher and recursion][dispatcher] · [Recognizer
generator][generator] · [Pattern compiler][patterns] ·
[Milawa license notice](../../../NOTICES/milawa/LICENSE.md)

| File under `books/projects/milawa` | SHA-256 |
| --- | --- |
| [`ACL2/levels/level2.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level2.lisp) | `2a27ac4f4f8bb1c206bc2098197308ca264b4a0af95a8a0ba123d45f5a75357b` |
| [`ACL2/defderiv/context.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp) | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| [`ACL2/defderiv/defderiv.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp) | `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` |
| [`ACL2/build/prop.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp) | `5a703171d86298ca3d30129d4c9c13fcfcb1b30e4818738d3b7b6e147513cbd4` |
| [`ACL2/rewrite/prop.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp) | `59b2b213ac8b25461e111ad853786e0c9c8b6fde79779d782c3c30b9ef6db0f0` |
| [`ACL2/clauses/prop.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp) | `4ca7e5decd893965ce5861be95770c5e20fef37505439ba76ecc9cb617751d37` |
| [`ACL2/bootstrap/level2/level2.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level2/level2.lisp) | `d75af4ecaaa158446224391be3675015d4b9fcbc1411b94de2025e5d91444660` |
| [`milawa.lsp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp) | `7d02cc564b294aa6239567f2f368e52ce54fbbce2e81f4458c56a86da1b7c2ce` |
| [`milawa2.lsp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp) | `0a1b7b652d001c1ea165fd0654f56c1e32542c1e42631bff9ec9bfc40ac03431` |

Here `(V X Y)` is disjunction and `(! X)` is negation. The prefix notation
preserves the source grouping.

| Method | Ordered child conclusions | Claim | Supplied formulas |
| --- | --- | --- | --- |
| [`BUILD.COMMUTE-OR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L42) | `(V A B)` | `(V B A)` | — |
| [`BUILD.RIGHT-EXPANSION`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L49) | `A` | `(V A B)` | `B` |
| [`BUILD.MODUS-PONENS`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L57) | `A`, `(V (! A) B)` | `B` | — |
| [`BUILD.MODUS-PONENS-2`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L67) | `(! A)`, `(V A B)` | `B` | — |
| [`BUILD.RIGHT-ASSOCIATIVITY`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L77) | `(V (V A B) C)` | `(V A (V B C))` | — |
| [`BUILD.DISJOINED-LEFT-EXPANSION`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L87) | `(V P A)` | `(V P (V B A))` | `B` |
| [`BUILD.DISJOINED-RIGHT-EXPANSION`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L97) | `(V P A)` | `(V P (V A B))` | `B` |
| [`BUILD.DISJOINED-CONTRACTION`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L108) | `(V P (V A A))` | `(V P A)` | — |
| [`BUILD.CANCEL-NEG-NEG`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L118) | `(! (! A))` | `A` | — |
| [`BUILD.INSERT-NEG-NEG`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L125) | `A` | `(! (! A))` | — |
| [`BUILD.LHS-INSERT-NEG-NEG`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L133) | `(V A B)` | `(V (! (! A)) B)` | — |
| [`BUILD.MERGE-NEGATIVES`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L149) | `(! A)`, `(! B)` | `(! (V A B))` | — |
| [`BUILD.MERGE-IMPLICATIONS`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L187) | `(V (! A) C)`, `(V (! B) C)` | `(V (! (V A B)) C)` | — |
| [`BUILD.DISJOINED-COMMUTE-OR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L209) | `(V P (V A B))` | `(V P (V B A))` | — |
| [`BUILD.DISJOINED-RIGHT-ASSOCIATIVITY`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L292) | `(V P (V (V A B) C))` | `(V P (V A (V B C)))` | — |
| [`BUILD.DISJOINED-ASSOCIATIVITY`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L310) | `(V P (V A (V B C)))` | `(V P (V (V A B) C))` | — |
| [`BUILD.DISJOINED-CUT`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L341) | `(V P (V A B))`, `(V P (V (! A) C))` | `(V P (V B C))` | — |
| [`BUILD.DISJOINED-MODUS-PONENS`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L351) | `(V P A)`, `(V P (V (! A) B))` | `(V P B)` | — |
| [`BUILD.DISJOINED-MODUS-PONENS-2`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L368) | `(V P (! A))`, `(V P (V A B))` | `(V P B)` | — |
| [`BUILD.LHS-COMMUTE-OR-THEN-RASSOC`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L40) | `(V (V A B) C)` | `(V B (V A C))` | — |
| [`RW.CREWRITE-TWIDDLE-BLDR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp#L40) | `(V (V A B) C)` | `(V B (V A C))` | — |
| [`RW.CREWRITE-TWIDDLE2-BLDR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp#L62) | `(V (V (V A B) C) D)` | `(V (V B C) (V A D))` | — |
| [`CLAUSE.AUX-SPLIT-TWIDDLE`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L86) | `(V (V A C) (V B C))` | `(V A (V B C))` | — |
| [`CLAUSE.AUX-SPLIT-TWIDDLE2`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L151) | `(V (V A (V B P)) Q)` | `(V (V P Q) (V A B))` | — |
| [`CLAUSE.AUX-SPLIT-DEFAULT-3-BLDR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L62) | `(V P (V A Q))` | `(V (V A P) Q)` | — |
| [`CLAUSE.AUX-LIMSPLIT-CUTOFF-STEP-BLDR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L50) | `(V (V A P) Q)` | `(V P (V A Q))` | — |

## Checked contract

`Level2.rule_accepts_iff_source` proves the local Boolean guard equivalent to
the stated source contract for every catalog entry and arbitrary typed
formulas and arity tables. `Level2.step_accepts_iff_source` accounts for the
claim syntax check at the dispatcher. The formalized source contract starts
from typed, well-shaped appeals. Source extraction and comparison supply the
connection to the pinned Lisp definitions.

`Level2.rules_certified` checks each symbolic recipe in the kernel. The
recipes use Level 1 propositional schema, expansion, contraction,
associativity and cut. Any formula used in a primitive step comes from
checked child conclusions or the recognizer's supplied-formula arity checks.
`Level2.refinement` proves that the executable reduction produces a checked
Level 1 appeal for every accepted Level 2 appeal, with the same claim and
context. `Level2.level_contract` gives contextual Level 1 derivability.
`Level2.check_sound` gives validity under every valuation of an interpretation
that satisfies `Level1.Compatible` and `Context.Satisfies`. These premises cover
base evaluation and ordinal well-foundedness, and validity of the context's
definitions, axioms and theorems. The caller supplies the context and its model.
[Level 1 proof contract](milawa-level1.md#proof-contract)

## Restricted milestone for typed proof checking

`LEVEL2.PROOFP(x, axioms, thms, atbl)` calls `LEVEL2.FLAG-PROOFP` with
`PROOF`. The flag checker checks the root step and then the subappeal list,
with the same three tables at every node. `LEVEL2.PROOF-LISTP` starts that
same recursion in `LIST` mode. Its raw list recursion stops at any atom.
The Lean entry point takes one typed appeal, and its child lists are proper
by construction, as required by the source appeal recognizer. Syntax is
checked on each visited claim. The well-shaped source appeal and table
guards are the domain of source comparison. [Proof wrappers][wrapper] ·
[Standalone appeal recognizer][appealp]

Level 2 adds no global membership or primitive-arity gates to that wrapper.
The additional step clauses use the arity table only at the indicated local
gates. The fallback keeps axiom and theorem membership separate and uses
the first matching arity entry. Lean follows the exported standalone Level 1
profile. ACL2's development-only `SKIP` clause is excluded from that export.
Definitions are model obligations in Lean, and a defining equation is
available to `AXIOM` when it is in the supplied axiom list. The same context
is used for reduction. [Dispatcher][dispatcher] · [Level 1 export][export]

There are 26 recognizers and 24 high-builder registrations in the bootstrap
top book. `BUILD.DISJOINED-ASSOCIATIVITY` and
`CLAUSE.AUX-LIMSPLIT-CUTOFF-STEP-BLDR` are present in the checker and absent
from that builder registration list. The catalog follows the checker.
[Bootstrap export and builder registrations][bootstrap]

The standalone admission layer initializes and evolves the tables. In
proof-checking builds, `VERIFY` checks syntax, arity, raw appeal shape and
the exact requested conclusion, calls the active checker, then records the
theorem. `DEFINE` checks an ordered termination proof list under the proposed
arity before admitting an equation. `SWITCH` looks up the exact fidelity
claim in the theorem table before replacing the active checker. These are
separate from the typed checker contract. Serialized Lisp decoding, the
historical context and admission sequence, and equivalence to evaluation of
the admitted wrapper and delegates remain outside this milestone.
[Standalone admission][admission] · [Fidelity and switch][switch]

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level2.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level2/Tests.lean
```

[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level2.lisp#L43-L151
[generator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L324-L337
[patterns]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L683-L787
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level2.lisp#L103-L150
[appealp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L540-L557
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L1150-L1192
[bootstrap]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level2/level2.lisp#L39-L135
[admission]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1759-L1851
[switch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1648-L1682
