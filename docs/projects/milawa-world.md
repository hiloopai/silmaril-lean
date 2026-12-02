# Milawa world predicates

`Silmaril.Logic.Milawa.World.Defs` supplies the world, theory, rule and
hypothesis types for the world rewriters and the tactic skeleton compiler.
The types use the [Level 1 typed syntax and context](milawa-level1.md).
The source is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Canonical source notice](../../NOTICES/milawa/LICENSE.md)

| Source predicate | Shared check | Exact typed fields checked |
| --- | --- | --- |
| `tactic.worldp` | `World.shapeOk` | Definition equations have distinct variable formals and scoped bodies. Every theory tree checks all buckets against the node’s leading symbol and checks its subtrees. Every rule checks its equivalence function name and the syntax of its hypotheses, endpoints, restrictions and critical hypotheses. `noexec` uses the function-name predicate. World index and limits are naturals. World flags are Booleans, the beta mode and map keys are symbols, and hypothesis force mode has the three source values. [World aggregate][world-shape] · [Rule and hypothesis aggregates][rule-shape] · [Theory tree][theory-shape] · [Definition recognizer][def-shape] · [Function names][terms] |
| `tactic.world-atblp` | `World.arityOk` | Every rule in every theory and in `allrules` checks its binary equivalence, both endpoints, hypothesis terms, and critical hypotheses. Every definition equation checks arities. Restrictions are syntax-only in the shape predicate. [World arities][world-arity] · [Rule arities][rule-arity] |
| `tactic.world-env-okp` | `World.envOk` | Every theory rule and allrules entry needs exact membership of its rule clause in the theorem table. The formula uses the right-associated disjunction of the negated hypothesis literals followed by the equivalence literal. World definitions need exact equation membership in the axiom table. [World environment][world-env] · [Rule formula][rule-clause] · [Rule environment][rule-env] |

The arity and environment correspondence follows the source guards on
shaped worlds. The typed API uses proper lists and Milawa symbol names,
with no raw object decoder. It preserves repeated bindings, world indices
and buckets, and the source theory shape does not impose tree ordering.
`worldsOk` checks every world, including shadowed entries.
`World.find` and `World.theory` resolve the first matching binding.
A missing named theory produces the empty theory. `World.find_ok` gives all
three established checks for a result returned from a validated list.
[Source lookup][world-find] · [Named theory lookup][world-control]

The standalone checker uses fast world-list predicates in its static checks.
This interface uses their direct per-world predicates at the typed boundary.
The full world record preserves the tactic compiler's metadata. Each
rewriter separately limits the rule application branches it executes.
[Static world checks][world-check]

[world-shape]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L46-L89
[world-arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L93-L98
[world-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L164-L170
[world-find]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L267-L273
[world-control]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L71-L83
[world-check]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/world-check.lisp#L310-L355
[rule-shape]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L42-L165
[rule-arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L183-L193
[rule-clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L263-L280
[rule-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L368-L371
[theory-shape]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/theoryp.lisp#L172-L239
[def-shape]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/definitions.lisp#L42-L64
[terms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L172-L212
