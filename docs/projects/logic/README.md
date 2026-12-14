# Logic and proof systems

[All projects](../README.md)

[Institutions and consequence](#institutions-and-consequence) ·
[Calculi and specification languages](#calculi-and-specification-languages) ·
[Proof search and checking](#proof-search-and-checking)

## Institutions and consequence

For the public Lean interface, see the [institution facade](logic-inst.md). For concrete
interpretations and consistency claims, see [formal rows](../formal-rows.md).

- **[Logics and institutions](logic.md)** — HOL, Metamath, ZF/ZFC, arithmetic, proof
  translations and Hets-style development graphs.
- **[Axiom inclusion and the Isabelle extension functor](axiom-lattices.md)** — Raw presentations,
  closed theories, model restriction and two HOL instances with the semantics of four rule schemas.
- **[Isabelle2026 object logics](isabelle-logics.md)** — Thirteen axiom families, their
  unfolded institutions, native comparisons and the limits of the released rules.
- **[The logic graph](../logic-graph.md)** — Registries of institutions, comorphisms, morphisms,
  rooms and corridors over the library's Lean declarations (types and edge endpoints checked by
  Lean, facts with their axioms), an audit of what the registry omits, the pinned Hets logic
  graph the records relate to, and the explorer's graph, table, registry and coverage pages.
- **[Lem standard linker](lem-standard.md)** — Start here to link named source files,
  resume typed imports and transfer named claims to HOL4 and Isabelle/HOL.
- **[Defined Lem developments](lem-development.md)** — Linked names, defining
  equations, import contracts and proof transfer for HOL, HOL4 and Isabelle/HOL.
- **[Lem to HOL sequents](lem-targets.md)** — Specialization, shallow interpretation,
  proof borrowing and model coverage for the HOL sequent institution.
- **[Lem to Isabelle/HOL](lem-isabelle.md)** — Pure binders, the HOL sequent bridge,
  a parsed lemma with a proof tree, recursive equations and inductive predicates.
- **[HOL4 as a target for Lem](logic-hol4.md)** — Qualified constants, typed lowering to HOL,
  Lean implementations and conservative definitions.
- **[Operational institutions](operational-institutions.md)** — Labelled step institutions
  and proved simulations for general, register, stack, and Wasm-style machines, with public x86
  and Wasm Core adapters.
- **[Common Logic and structured institutions](logic-common-logic.md)** — Common Logic
  (ISO/IEC 24707) core, first-order, many-sorted and finite-list readings, CLIF source
  presentations; first-order logic over finite lists; structured-institution constructions.
- **[Isabelle proof translations](derivation-translations.md)** — Proof trees,
  deductive inclusion and compatible model reducts for axiom presentations.
- **[Consequence systems](consequence-systems.md)** — Named consequence relations `Γ ⊢ φ`
  (`Ax → C → Prop`): Lean definitions, unions, intersections, differences and erasures of
  witness systems (types of derivations); the standard problems — member judgments,
  universality, context-universality and deriving a chosen `ff` (kept apart), soundness and
  completeness for a target, translations that preserve or reflect consequence; the explorer's
  Systems page.

## Calculi and specification languages

For a model of strategies and effects, see [game semantics](games.md).

- **[Forsp](../forsp/README.md)** · **[Forth](../forth/README.md)** · **[Lisp](../lisp/README.md)** —
  [Run the interpreters together](forsp-forth.md) and compare stack effects and primitive profiles.
- **[Lem directives](lem-directives.md)** — Typed expansion under binders,
  polymorphic instantiation and consequence after eliminating definitions.
- **[Lem classes](lem-classes.md)** — Qualified Core schemes, dictionary operations
  and ordered resolution of ordinary and default instances.
- **[Lem numeric polymorphism](lem-numeric.md)** — Symbolic size constraints,
  checked specialization and positional vector semantics in Core and internal HOL.
- **[Lem type inference](lem-inference.md)** — Most general unifiers, rank-one
  elaboration into Core, principal schemes and ambiguity checks.
- **[Lambda calculi](lambda-cube.md)** — Eight cube corners, STLC categorical semantics,
  System F/Fω parametricity and institution graphs.
- **[Type theories](logic-type-theory.md)** — Extensional and intensional MLTT (W-types,
  indexed and mutual inductives, set models), λΠ-modulo (LF) presentations and native encodings,
  and the calculus of inductive constructions, as institutions.
- **[Duoidal calculus](duoidal-calculus.md)** — Typed equations and directed refinement,
  Pos-enriched soundness, and a certified noninvertible interchange.
- **[Lem pattern matching](lem-patterns.md)** — Scoped pattern resolution, first-match
  semantics and verified lowering of partial and covered matches to Core.
- **[Lem source coverage and library](lem.md)** — Target-specific file audits, checked Boolean imports and scalar interpretations.
- **[Lem source language](lem-surface.md)** — File parser, untyped syntax,
  source imports and grammar coverage against the upstream parser.
- **[Lem file linking](lem-elaboration.md)** — Scoped modules, typed definitions,
  shallow evaluation of parsed assertions and internal HOL proof transfer.
- **[Recursive Lem functions](lem-recursion.md)** — Mutual and nested
  calls, structural termination checking and validity of lowered HOL equations.
- **[Lem type groups](lem-datatypes.md)** — Checked records and mutual variants,
  nominal model extension, structural induction and typed pattern destructors.
- **[Lem expressions](lem-core.md)** — Linked terms, checked type recovery,
  Lean denotation and assertion soundness via sorted internal HOL.
- **[Lem inductive relations](lem-indreln.md)** — Positive mutual rules,
  simultaneous induction, generated Core predicates and their internal HOL interpretation.
- **[Abstraction Logic](abstraction-logic.md)** — Shaped binders and schematic substitution,
  an institution of rules with general valuation spaces, deductive soundness, and profiled
  comparisons with UFOL and propositional logic.
- **[Algebraic specification and matching logic](logic-algebraic-matching.md)** —
  Many-sorted, varying-sort, order-sorted and dependent-family equational logics, initial
  algebras and quotients, the finite-sorted compiler, equational λ-calculi, and matching logic
  (first-order, fixed-point, guarded, general fixed-point, sort maps) with their translations.
- **[Kore](logic-kore.md)** — The K framework's matching-logic core: first-order, positive
  and general fixed-point logics, builtin domains, hooked sorts and external hooks, module
  theories, conditional operational semantics with all-path reachability, updates and a native
  compiler.
- **[Hoare, separation and hybrid logics](logic-hoare-separation.md)** — First-order Hoare
  logic, separation logic (first-order, parameterized heaps and lists, matching-logic reading),
  term rewriting, hybrid and polyadic modal logic, STLC model restriction.
- **[Modal logics](logic-modal.md)** — Normal modal K, the modal μ-calculus (vectorial and
  finite-vector fixed points, substitution), PDL, CTL, reachability logic over matching-logic
  fixed points, and Wasm step observations as a modal logic: institutions with the comorphisms
  between them.
- **[Temporal logics](logic-temporal.md)** — LTL (NNF, tableau, recurrence), CTL* (finite and
  infinite paths, compilers into the modal μ-calculus) and Büchi automata as institutions.
- **[Temporal Logic of Actions](tla.md)** — Standalone Simple and General TLA semantics and
  named TLA+ syntax for modules, expressions and proofs.

See also [HOL in Lean](../logic-hol.md) and [Isabelle/Pure and axiom extensions](isabelle-institutions.md).

## Proof search and checking

For the broader prover developments, see the [ACL2 roadmap](acl2-standard-roadmap.md),
[Metamath](../metamath.md) and [Milawa Level 11](milawa-level11.md).

- **[SMT-LIB institutions](logic-smt.md)** — SMT-LIB logics as institutions (UFLIA scripts,
  elaboration, model maps, quantified binders and renaming, sort maps, real arithmetic sources)
  and satisfiability for institutions.
- **[Proof-producing solvers](proof-producing-solvers.md)** — From institutional premises and
  goals to checked SAT witnesses and refutations, with ATP adapters, DPLL(T), EUF, tableaux,
  integer certificates and Nelson–Oppen combination.
- **[First-order LFP, e-graphs and definite programs](logic-lfp-egg.md)** — First-order logic
  with least fixed points and its Boolean fragment, the egg and egglog core logics with named
  sources and the functional first-order graph institution, definite programs and their
  translation to first-order logic.
- **[Egglog and Prolog institutions](logic-egglog-prolog.md)** — Egglog lattice rules and
  least models, the functional first-order reading, egg-to-egglog; Prolog constraint Horn
  clauses and Herbrand initiality.
- **[Milawa Level 1](milawa-level1.md)** — Typed appeals for the 12 standalone rules,
  contextual derivability, compatible-model soundness, and composable checker refinements.
- **[Milawa Level 4 cutoff](milawa-level4-limsplit-cutoff.md)** — Typed limited-split cutoff
  guard and checked Level 1 appeal construction.
- **[Milawa Level 5](milawa-level5.md)** — Typed guards and same-context Level 1 derivability
  for the 25 new rules, plus the wrapper and predecessor contract.
