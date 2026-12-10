# ONNX operator profiles and equations

[The ONNX format modules](../../../Silmaril/Formats/ONNX/Defs.lean) describe inert
top-level graphs and check naming, single assignment, and resolution in node
order. They record the IR version and domain imports and retain optional port
positions. An initializer descriptor records its logical tensor type and shape.

[Operator profiles](../../../Silmaril/Languages/ONNX/Profiles/Defs.lean) pin one IR
version (at least 4) and one positive opset version per imported domain. Domain
names use exact string equality, with the empty string denoting the default
domain. Catalog rows admit an operator at an exact domain opset and concrete
ordered input and result types. A newer opset can reuse the catalog and add rows
for its own version. Version selection uses exact matching, so a row for an
older version alone gives no support at a newer one. The profile author chooses
the catalog and supported IR version.

`Profile.AdmitsModel` checks the recorded IR and imports against the profile
(import order is immaterial), the existing structural graph predicate, and a
supplied assignment of tensor descriptors to value names. Each present port
gets its type from that assignment. All input ports and exactly one output port
are required, and every node's ordered port types must match an admitted row.
Input and output annotations must agree in dtype and every concrete extent.
Initializer descriptors must agree exactly. This is a decidable check of a
supplied assignment. The current entry points leave type inference, payloads,
and elaboration from graphs to expressions to future work.

## Expressions, interpretations, and maps

[The institution API](../../../Silmaril/Languages/ONNX/Institution/Defs.lean) uses
Silmaril's [fixed-sort equational institution](../../../Silmaril/Logic/Algebraic/ManySorted/Defs.lean)
via [a signature constructor in SSA](../../../Silmaril/SSA/ONNX/Defs.lean).
Sorts are concrete tensor descriptors. An application uses an admitted
symbol with terms at exactly its ordered input sorts and has the symbol's
single result sort. A variable refers to a position in a finite sorted
context. A sentence equates two expressions at a common sort under every
assignment to that context.

An interpretation supplies a carrier type at every sort and a total function
of the indicated types for every admitted symbol. The interface permits
arbitrary carriers, including empty ones, and imposes no operator-specific
equations. To reason about a specific operator meaning, supply the intended
carriers and functions or state the equations the interpretation must
satisfy. For example, elementwise Boolean negation at scalar shape has carrier
`Bool` and operation `Bool.not`.

A profile map `f : p ⟶ q` selects a target symbol for every admitted source
symbol at the same ordered input and result sorts. It can rename symbols or
select a symbol in a different domain, opset, or IR profile. It can also
identify distinct source symbols at a common port signature. The map leaves
variable positions and their sorts fixed. Expressions and sentences move
forward from `p` to `q`. Interpretations move backward from `q` to `p` by
precomposing the target's operator lookup with `f` and retaining its carriers.

[Theorems](../../../Silmaril/Languages/ONNX/Institution/Thms.lean) prove evaluation
commutes with this translation and that `q`'s interpretation satisfies the
translated sentence exactly when its reduct satisfies the source sentence.
Translation and reduct obey identity and composition, with reduct composing
in reverse order. The profile map is a map of typed symbols; any claim that
its reduct agrees with an independently given source interpretation requires
a separate proof. Official ONNX version conversion and general ONNX execution
are outside this API.

[The checked example](../../../Silmaril/Languages/ONNX/Institution/Examples.lean)
starts with a structurally valid two-node graph over an illustrative
`example.org::Flip` (IR 7, custom opset 1, default opset 13). The recorded imports
are in a different order from the profile's. Its corresponding hand-written equation
`Flip(Flip(x)) = x` maps to `Not(Not(x)) = x` in a scalar Boolean profile
for the default domain (IR 8, imported opset 13). It holds in the Boolean
negation interpretation and its reduct. `Flip(x) = x` and its translation
both fail on `false`. Separate checks reject a wrong IR version, a duplicate
import, a wrong domain, a stale opset row, an omitted port, and a mismatched shape.

## Coverage milestones

1. Add versioned schema fixtures with explicit optional and variadic slots,
   multiple results, scalar attributes and defaults, and tested schema revision
   selection. Currently catalogs specialize operators to required ports and
   one result. The graph syntax carries no attribute payloads.
2. Add explicit type parameters and shape constraints for a few operators,
   with checked fixtures for symbolic or unknown extents, broadcasting,
   and an initializer that defaults a same-named input. Current checks require
   exact concrete tensor types. Sparse tensors, sequences, maps, and optional
   value types are outside the fragment.
3. Elaborate the checked flat graph fragment into typed terms with named
   inputs and initializer parameters, and prove its port assignment and
   output correspondence. Add concrete tensor interpretations operation by
   operation, with stated conventions for numeric edge cases.
4. Extend IR syntax and typing with nested graphs and lexical capture, then
   define branch and loop interfaces for `If`, `Loop`, and `Scan`. Model
   function-local opset imports, overloads, attributes and call expansion in
   a separate function scope. Nested graphs, control flow, and local functions
   are currently unsupported.

The scope is an in-memory graph and algebraic specification. Parsing,
initializer bytes, external weight handling, and runtime integration are
outside this development.

## Checks and references

```sh
lake build --wfail +Silmaril.Formats.ONNX.Examples +Silmaril.Languages.ONNX.Institution.Examples
make check CHECK_TARGETS='+Silmaril.Formats.ONNX.Examples +Silmaril.Languages.ONNX.Institution.Examples'
```

- ONNX v1.20.1, [IR specification](https://github.com/onnx/onnx/blob/d3f6b795aedb48eaecc881bf5e8f5dd6efbe25b3/docs/IR.md)
  and [operator documentation for Not](https://github.com/onnx/onnx/blob/d3f6b795aedb48eaecc881bf5e8f5dd6efbe25b3/docs/Operators.md#not).
- Joseph A. Goguen and Rod M. Burstall, *Institutions: Abstract Model Theory for
  Specification and Programming*, 1992, Appendix A1.
  [doi:10.1145/147508.147524](https://doi.org/10.1145/147508.147524)
