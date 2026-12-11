# Reading typed Lem source expressions

Import `Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms`. The reader
checks an existing, typed Core term against an original Lem expression.
Use it when a saved body or a callback already supplies the type arguments
and the application structure. It does no inference of global instances.

## Ordinary expressions

In `Silmaril.Logic.Lem.Reconstruction.Expression`, call

```lean
Read.ordinary? w ns (ps := ps) ls Γ e t
```

Here `ps` names the type parameters, `ls` lists locals starting at index
zero, `Γ` gives their types, and `e` is a `Surface.ExprNode`. The returned
subtype contains a `Tree w.lookup ns ps (ordinary ps) ls Γ e a` and a proof
of `tree.emit noForms = t`. Keep the original outer span by pairing the
input expression with the tree in a `Located`. Use `Tree.typing`,
`Tree.ordinary_lowers` and `Tree.ordinary_eval` for the source judgment,
lowering and open value, respectively.

The reader covers each ordinary rule. It checks local shadowing, resolves
canonical names, and checks the scheme and symbol of the supplied reference.
The reference retains its entire type substitution. It peels application,
source grouping, ascription, infix syntax, simple curried binders and local
bindings. Conditionals, right-nested tuples and lists require the installed
heads at the exact types. A beta-equivalent replacement can fail this check.

The default path limit `Read.depth e` counts wrappers, implicit applications,
currying, nested constructors and annotations. Override it with `(fuel := k)`.
Failure is inconclusive. For instance, `World.symbolEq` may lack a comparison
for a symbol, a type annotation may require a specialized checker, or the
term may use an installed rewrite. There is no assumption that all symbols
are decidable, or that the search finds every derivation.

## Combining forms

A `Read.Proposer w code ok` examines a source site and its supplied term.
A successful proposal supplies a tag, ordered child sites with their terms,
an exact assembly equation, and the local side condition. Children can use
different contexts. Use `Read.argument?` and `Argument.assemble` to split
and rebuild an application. `Read.same?` compares erased syntax and recovers
typed equality, including hidden type arguments.

```lean
Read.read w ns (c.sum d) (p.sum q) (left.sum right).step k ls Γ e t
```

The reader tries ordinary rules first. It then recursively checks each
proposed child with the joint reader and a smaller budget. Either profile
can therefore occur under the other. A left proposal takes priority even
if its children fail. For overlapping forms use a custom `Read.Step` with
backtracking. Supply enough fuel for synthetic child syntax.

The result carries `.tree`, `.emits` and `.meets`. Its `.lowers` theorem
requires a `Licensed` rule for each profile. Its `.eval` theorem requires
the model to interpret the data and list operations and requires a
`Realizes` law for each profile at the chosen type assignment. The result
is equality of functions on local environments. Combine the local laws
with `Licensed.sum` and `Realizes.sum`. No semantics of a printer directive
or foreign implementation follows solely from syntactic equality.

## Reproduce

```sh
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Tests
lake env leanchecker Silmaril.Logic.Lem.Reconstruction.Expression.Read.Tests
```

See the [kernel examples](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Tests.lean)
and [source judgments](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Thms.lean).
