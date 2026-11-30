# A small shared flow layer

## What to reuse

| Existing code | Role and boundary |
| --- | --- |
| [Compact](../../../Silmaril/Compiler/C/Compact/Thms.lean) | Keep the signed-int tree, Ail recognizer, origin sidecar and `compact-c-i32-v1` codec. `project_sound` is a shape/scope theorem about the original Ail. `FunctionProjects.activation` is an evaluator theorem under matching initialized entries, frame types and sufficient fuel, not an argument-setup or Core theorem. |
| [C0](../../../Silmaril/Compiler/C/Sem/C0/Defs.lean), [C1](../../../Silmaril/Compiler/C/Sem/C1/Defs.lean), [C2](../../../Silmaril/Compiler/C/Sem/C2/Defs.lean), [C3](../../../Silmaril/Compiler/C/Sem/C3/Defs.lean) | Existing typed-Ail interpreters: integer/control, flat memory, aggregate layout, then floating types. Reuse domains and supported operations where they agree with the chosen contract. The ladder's deterministic choices and flat-address/lifetime abstractions are not a provenance or all-schedules proof. The ladder's rung numbers are unrelated to the workstream IDs below. Later rungs add function pointers/varargs, heap, compound literals and stdio; none needs a rewrite for this prototype. |
| [Layout](../../../Silmaril/Cerberus/Mem/Layout/Defs.lean), [Memory](../../../Silmaril/Cerberus/Memory/Thms.lean), [data layout bridge](../../../Silmaril/Data/Layout/Cerberus/Defs.lean) | Inspect Cerberus's `typeLayout`/`memberOffsets` and memory APIs before adding layout arithmetic. The separate data layout bridge is useful as a cross-check; importing it should not force a region dependency change. |
| [Integer casts](../../../Silmaril/Cerberus/Elaboration/IntegerCasts/Thms.lean), [floating](../../../Silmaril/Cerberus/Floating/Defs.lean), [literal frontend](../../../Silmaril/Cerberus/Frontend/Literal/Defs.lean) | Use the existing cast guard and stated floating profile. C3 models binary32 and binary64, but pinned Core uses binary64 for all real types; the selected elaborator accepts less syntax than either model can evaluate. Literal tokenization is not an object-storage semantics. See the [scalar workstream](workstreams.md) for exact limits. |
| [ElabAil](../../../Silmaril/Project/Shapes/C/Defs.lean), [ElabC0](../../../Silmaril/Compiler/C/Sem/ElabC0/Defs.lean), [ElabC2](../../../Silmaril/Compiler/C/Sem/ElabC2/Defs.lean), [ElabC3](../../../Silmaril/Compiler/C/Sem/ElabC3/Defs.lean) | Keep exact Cerberus Ail-to-Core elaboration equalities separate from the execution checks in the `ElabC*` ladder. Successful checked elaborations on closed programs are useful evidence, not an entry-parametric simulation. [CanonicalRefines](../../../Silmaril/Project/Shapes/CompilesTo/Translate/Defs.lean) and the [Core institution](../../../Silmaril/Cerberus/Institution/Defs.lean) offer existing observation interfaces. |
| Legacy MiniC; [WordC](../../../Silmaril/Compiler/Decompile/WordC/Defs.lean) | Read-only MiniC study: `ProgramVC/C/Lang.lean` used a named store and checked arithmetic; `ProgramVC/CoreToMiniC/{Structural,Exact}.lean` separated structural recognition from a closed validation route. This project borrows those distinctions, not code. WordC's unsigned wrapping expressions are for the binary-to-C direction, not a signed C-source embedding. |

## Execution and proof interfaces

[Flow.Defs](../../../Silmaril/Compiler/C/Flow/Defs.lean) is deliberately smaller
than a typed IR or a C frontend. Its entry points are:

```text
Step State Stop Result   = State → Except Stop (Result × State)
Decls Decl Expr          = List (Decl × Expr)
Decls.run sem decls      : Step State Stop Unit
Stmt Decl Expr           = skip | ret Expr | declare (Decls Decl Expr)
                         | branch Expr Stmt Stmt | seq Stmt Stmt
Body Decl Expr           = { decls : Decls Decl Expr, code : Stmt Decl Expr }
Body.run sem body        : Step State Stop (Control Value)
Control Value            = next | returned Value

Semantics Decl Expr State Value Stop:
  eval     : Expr → Step State Stop Value
  initLocal : Decl → Value → Step State Stop Unit
  truth    : Value → Step State Stop Bool
```

The declaration descriptor and initializer need not have the same type. The
dialect checks types and performs conversions, supplies dynamic representations,
and owns any layout, lifetime and initialization invariants. Declaration
initializers run in order and see the state left by earlier declarations. A
branch executes one arm after evaluating the test. A statement sequence runs
its suffix only on fallthrough; it propagates returns and stops. A declaration
extends state, not lexical scope: the shell has no allocation cleanup or scope
exit. Use normalized bodies with no observable scope exit or lifetime shrinkage.
`Except` does not retain a post-state on a stop; a dialect that must observe
events before a stop has to retain them explicitly, not silently drop them.

Flow itself has no C evaluation semantics: `eval` and its state/effect relation
come from the dialect and its adapter. The current compact dialects use pure
expressions (they may read or stop, but do not update storage) and fix their own
operand order. Order can still affect which stop is reported. A C0 or Core
claim needs an explicit relation to that model; a deterministic compact run
does not prove that all C evaluation orders agree.

[Flow.Thms](../../../Silmaril/Compiler/C/Flow/Thms.lean) has two forms of composition:

- **Inside a body:** `Semantics.Agrees` assumes expression evaluation, local
  initialization, and truth conversion match on related inputs. Three explicit
  relations compare states, values and stops. `Decls.Rel.run`, `Stmt.Rel.run`
  and `Body.run_agrees` lift these local laws to matched syntax, using the
  updated state relation at each step. Successful outputs relate both the
  control result and final state; failures must match failures. There is no
  rule turning unsupported syntax or exhaustion into UB or a proof.
- **Across dialects:** `Step.Agrees.comp` composes the state, value and stop
  relations via `Via`, requiring a common intermediate entry and evaluator.
  A local ABI, bounds or initialization invariant belongs in the relation or
  the lemma establishing it; it must hold again at every continuation. One
  cannot chain two results merely because both mention the same source program.

[Compact.Flow.Thms](../../../Silmaril/Compiler/C/Compact/Flow/Thms.lean) proves
`Compact.Body.run_toFlow` by induction over the original body. The adaptation
factors leading declarations, then uses the shared evaluator with the same
signed-int expressions. It preserves return or stop for every slot array and
never falls through. It is conservative for this observation (the final private
slot store is forgotten); it is not a claim that every flow body is in the old
fragment. The old evaluator, type/scope checker and explorer declarations remain
independent and unchanged. The previously proved C0 activation relation lifts
through this equality after an entry has been established.

## Which relation to use

- **Conservative embedding:** old admitted inputs remain admitted; match
  both the normal and stopped results with an explicit observation and state
  relation. If totality or reflection of syntax is claimed, prove it separately.
- **Partial recognition:** an Ail recognizer relates an exact *accepted* input
  to the compact tree. Rejection establishes nothing about the program's
  behavior. Report structural correspondence separately from semantic comparison.
- **Core refinement:** relate initialized slots to live Core objects and the
  surrounding continuation, then show that on compact success every admissible
  maximal Core run terminates safely with a matching observation. Treat prefixes,
  divergence, scheduling, UB and compact stops separately. A single forced run
  and an elaboration equality cannot prove the relation for all entries.
  [`CompRel`](../../../Silmaril/Compile/Category/Rel.lean) is an eventual home
  for a program relation only once its `Valid`/observation obligation is proved.
  [`Inst.CoHom`](../../../Silmaril/Logic/Institution/Morphism.lean) translates
  sentences forward and reduces models backward with a satisfaction equivalence;
  trace inclusion alone usually only transfers universal safety in one direction.
  Do not add either abstraction to the executable evaluator.
