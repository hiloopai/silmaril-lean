# Typed word diamond return observations

The scoped MLIR block of a machine word diamond now translates along a typed
signature map. In the induced target model, satisfaction of a transported
concrete call is equivalent to the corresponding RTL.SSA oracle return and
to the λSSA evaluation at exit zero. Both comparisons include the unchanged
ambient state. The machine lemmas are in
[the public theorem header](../../../../Silmaril/Machine/SeaOfNodes/Diamond/RTL/MLIR/Institution/Thms.lean).

The inputs pinned at task start were the checked diamond at
`ff0ee8b58d619189060403198e631cd0a25931a9` and typed module translation at
`5d69e6689839cdb626b1637b531601df26ec77f0`. The integration base
`25aa74406a926b3b700b45660e086b07dff24fef` contains both commits. [Diamond input](https://github.com/hiloopai/silmaril-lean/commit/ff0ee8b58d619189060403198e631cd0a25931a9)
· [Module translation input](https://github.com/hiloopai/silmaril-lean/commit/5d69e6689839cdb626b1637b531601df26ec77f0)
· [Integration base](https://github.com/hiloopai/silmaril-lean/commit/25aa74406a926b3b700b45660e086b07dff24fef)

## Signature map and observation

The base category is the repository's MLIR `Signature true`. An arrow maps
sorts and operation symbols while preserving operand, result, region parameter,
and yield slots. Identities use identity functions. Composition composes the
sort maps and passes each operation image through the next symbol map.

The concrete `transport` composes two arrows. `arithmetic` replaces the scoped
diamond's word constant, add, and subtract symbols with symbols whose model
invokes the scalar MLIR arithmetic model at width 64. It forwards comparisons,
predecessor dispatch, and isolated gamma operations at their existing profiles.
`includeWord` includes this dialect in the existing signature coproduct with
the standalone scalar arithmetic dialect. The target has standalone sorts for
all positive widths in addition to the scoped ports. These standalone sorts are
outside the image of the diamond's sort map, and the two copies of an i64 port
remain tagged. The target reduct along the composite is the original checked
scoped model. [Concrete definitions](../../../../Silmaril/Machine/SeaOfNodes/Diamond/RTL/MLIR/Institution/Defs.lean)

The observation sentence contains an equation between typed result tuples and
an initial and final ambient state. Satisfaction checks the equation on every
assignment and equality of the two states. A concrete call substitutes word
literals into the scoped body and compares its sole result with an expected
word literal. The institution's sentence map carries this closed equation to the
target, including the translated body and literals. The model functor runs in
the opposite direction. For a source sentence `φ` and target model `M`, the
law is `M ⊨ map f φ ↔ reduct f M ⊨ φ`. The concrete machine lemmas use the
two return agreement theorems of PR #5685 in this orientation. The fixture
evaluates a transported diamond on both predecessor edges, including an edge
returning the arithmetic result, and rejects a changed state.
[Return institution](../../../../Silmaril/SSA/MLIR/Institution/Return/Thms.lean)
· [Fixture](../../../../Silmaril/Machine/SeaOfNodes/Diamond/RTL/MLIR/Institution/Checks.lean)

## Body families

An index is a pair of ordered typed MLIR contexts for inputs and outputs.
`BodyFamily.reindex` restricts any target family along the induced map of these
indices, carrying target relations back by precomposition. A forward block
translation supplies additional data, a function at every source index that
lands in the corresponding restricted target fiber. Taking its graph yields
the lifted arrow of `bodyFunctor`. Block translation respects identity and
composition. Substitution commutes with the signature map, and evaluation of
the translated body in a target model agrees with evaluation in the reduct,
including within isolated regions.

The total category has objects consisting of an index type and a body family.
An arrow consists of an index map and a pointwise relation into the restricted
target. Its composition restricts the second relation before composing. The
restriction arrows compose and preserve identities. Inclusion at a fixed base
arrow gives the local order on lifts, and horizontal composition is monotone.
Reindexing preserves the tagged binary coproduct in each fixed-index fiber,
where constructors and the mediator are computed pointwise. This property is
about alternative bodies at one index. Module linking still requires its own
resolution and placement evidence. [Total category](../../../../Silmaril/Semantics/ModuleTranslation/Total/Thms.lean)

## Boundary

This arrow preserves the number and order of typed slots. Crossing layouts
that pack or split slots, change word widths, or change an ABI needs value
encoding and decoding laws plus a correspondence for typed block interfaces
and calls. Crossing effects needs a state and observation interpretation with
local execution evidence, including the treatment of memory writes, faults,
undefined behavior, or traces where applicable. The current state observation
is the pure frame condition. The machine claims concern finite returns of
the admitted word diamond and its existing lowerings.
