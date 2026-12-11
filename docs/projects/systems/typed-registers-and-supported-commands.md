# Typed registers and supported instruction families

These standalone Machine modules describe declared storage cells and select commands
from an existing dependent signature. The example implements two toy instruction
groups. It needs no Sail source AST.

## Register maps

Import [TypedRegister.Thms](../../../Silmaril/Machine/TypedRegister/Thms.lean).
The following declarations live in `Silmaril.Machine.TypedRegister`.

* `Descriptor Id Code` pairs a name with a code. The domain of `Context.code` is
  exactly the declared names. A descriptor belongs to the context when
  `d.code = Γ.code d.name`. `Context.descriptor_unique` proves uniqueness.
* `Map Γ Δ` maps names and codes forward. Its typing law is
  `Δ.code (f.idMap i) = f.codeMap (Γ.code i)`. Both maps may be many-to-one.
  `Map.IsEmbedding` asks for injectivity on **cells**. `Γ.inclusion P` and
  `Γ.widen h` preserve the underlying names and codes and are embeddings.
* `f.project` reads a target state of family `V` as a source state of family
  `V ∘ f.codeMap`. Projection composes in reverse order. If the source instead
  uses `U`, observing values requires a conversion `V (f.codeMap a) → U a`.
  Sending source writes may require a conversion in the other direction and a
  round-trip law. Typing alone supplies neither.
* `project_update_outside` hides a write outside the image. `project_update`
  uses injectivity to project a write in the image to just one cell. With merged
  names a single write can change several observed cells.

For [finite layouts](compositional-isa/register-layout.md), use `ofLayout` and `ofRename`.
`project_ofRename` identifies projection with the existing frame's `get`.
For a decidable subset, `Context.project_inclusion` does the same for
`RegisterFrame.subset`. These frames already provide write-back operations.

## Command selection and execution

Import [MemInterface.Supported.Thms](../../../Silmaril/Machine/MemInterface/Supported/Thms.lean).
Under `Silmaril.Machine.MemInterface`, `I.select P` has commands `{c // P c}`
and replies `I.Reply c.val`. `I.inclusion P` forgets the proof. Given
`h : ∀ c, P c → Q c`, `I.widen h` changes only the proof. Both are
`Interface.Hom` arrows with identity adapters from target replies to source
replies. Widening respects identity, composition and inclusion in the ambient
signature. Predicate inclusion alone imposes no condition on handlers.

`Supported.translate f` lifts an arrow to `V2.Free.FreeI` using the existing
interpreter and handler restriction. `Supported.run` uses a deterministic total
`V2.StepCat.StepModel`. For source handler `M` and target handler `N`,
supply a `StepHom (restrict f N) M` with state map `π`. For every target state
`s` and source command `c`, its obligation is

```text
if N.step s (f.cmdMap c) = (r, t)
then M.step (π s) c = (f.replyMap c r, π t).
```

`Supported.run_translate` lifts this obligation to equality of the returned
value and projected final state of the whole tree. `run_restrict` specializes
it to the pulled-back handler. A [byte-memory oracle](../../../Silmaril/Machine/MemInterface/V2/Sail/Defs.lean)
`MemStep cfg σ` fits a step model by swapping the command and state arguments.
The [SC/TSO bridge](../../../Silmaril/Machine/MemInterface/V2/X86/Bridge/Thms.lean)
instead compares relations by a one-way implication. Applying a signature
predicate there does not establish progress or supply a total handler.

## Footprints

[TypedRegister.Access.Thms](../../../Silmaril/Machine/TypedRegister/Access/Thms.lean)
constructs the step map for supported whole-cell reads and writes.
`run_inclusion` compares execution on the selected bank with execution on
the full bank followed by projection.

`Access.Program Γ V R W α` bounds reads by `R` and writes by `W` on every
branch. `execute_frame` preserves cells outside `W`. For a fixed tree,
`execute_agree` proves that states agreeing on `R` yield equal results and
still agree there. These are upper bounds, with no inference of minimality.

In the [example](../../../Silmaril/Machine/TypedRegister/Access/Examples.lean),
copy writes RBX and returns unit. Arithmetic writes RAX and returns a word
computed with the [pure Sail bitvector dialect](../../../Silmaril/SSA/Sail/Defs.lean).
Both signatures embed into their union. Despite disjoint destinations,
`order_matters` exhibits a read/write conflict. Reordering also requires
accounting for reply-dependent control, aliases, memory and other observable
effects when present. For disjoint *whole* footprints of framed pure updates,
see [RegisterLayout.Footprint.lift_comm_of_disjoint](../../../Silmaril/Machine/RegisterLayout/Footprint/Thms.lean).

## Sail reference and limits

The primary guide is Gray et al., [*The Sail instruction-set semantics
specification language*](https://www.cl.cam.ac.uk/~pes20/sail/manual.pdf),
15 March 2017, SHA-256
`97d4361a8b3f40ec1d405525832ed7ad06f80be7143421ec3f246675bd800a49`.

* §§2, 4.1, 5.3 and 6.8 motivate named, typed storage and assignment.
  §4.5 distinguishes `rreg` and `wreg`. The predicates here bound individual
  cells and do not implement Sail effect inference or dynamic footprints.
* §§2 and 6.7 group instruction, decode and execute clauses through scattered
  definitions. Predicate selection and its laws are library constructions.
  They neither assemble scattered clauses nor implement a decoder.
* **Verified differences at Sail commit `e9e7eb3180b84176272905fc5afa00f7efdd901d`.**
  The 2017 guide uses `register typ id` and recommends bitvectors in §4.1.
  The [pinned parser](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/parser.mly#L1318-L1328)
  accepts `register id : typ` with an optional initializer. A
  [typechecking fixture](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/test/typecheck/pass/while_MP.sail#L9)
  declares a Boolean register.

The model starts with a supplied state. Source elaboration, implicit
dereferencing, initialization, indexed banks, alias and subfield writes,
exceptions, recursive programs, instruction fetch and concurrent execution
are outside this development. No Sail or x86 conformance is asserted.

## Check

```sh
lake build --wfail +Silmaril.Machine.TypedRegister.Access.Examples
make check CHECK_TARGETS='+Silmaril.Machine.TypedRegister.Access.Examples'
make project-registry
```
