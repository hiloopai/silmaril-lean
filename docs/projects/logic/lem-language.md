# Typing Lem source before choosing a model

## Files and links

Start with [Language.Thms](../../../Silmaril/Logic/Lem/Reconstruction/Language/Thms.lean).
`FileTyped selection reg g src b u` checks one original file against
a registry and signature store. `b.register reg` publishes the
namespace, transitive imports and name restrictions. `u` carries the
schemes. `Linked` checks a permutation of the inputs, passing both
pieces of the interface to each successor. `Parses` additionally
checks `parseSources` on the exact filenames and strings.

The [two-file example](../../../Silmaril/Logic/Lem/Reconstruction/Language/Example.lean)
takes the client first, schedules its supplier first, types an inline
definition and checks the Boolean assertion at `Dep.flag`. Removing
the required import interface precludes any derivation for the client.

* [Files](../../../Silmaril/Logic/Lem/Reconstruction/Language/Files.lean)
  uses the existing import filter, module actions, promise discharge and
  nested block scopes. `declTyped_iff`, `fileTyped_iff` and `linked_iff`
  give reconstruction and its converse. Erasure rebuilds the declarations,
  including inactive siblings, and preserves filenames, spans and text.
* [Jobs](../../../Silmaril/Logic/Lem/Reconstruction/Language/Jobs.lean)
  types a definition at its local promise or proposed scheme and a
  claim at a Boolean matrix. Only leading unrestricted universals
  and justified dictionary inputs can move to the matrix telescope.
  [Sized claims](../../../Silmaril/Logic/Lem/Reconstruction/Language/Sized/Thms.lean)
  quantify over all assignments permitted by their observed calls.
* [Header](../../../Silmaril/Logic/Lem/Reconstruction/Language/Declarations.lean)
  lists the installation rules. `FileTree.position` retrieves the
  actual declaration and the typed job's stores by index.
  `FileTree.operands_eq` agrees with a separate traversal of the
  selected syntax, preserving order and duplicate operands.

## Typing without a total model

[Development.Models](../../../Silmaril/Logic/Lem/Reconstruction/Language/Meaning.lean)
relates initial and final valuations and returns the ordered propositions
to prove. It imposes the declaration equations and agreement on shared
symbols. It requires neither a translation nor the truth of an assertion.
Some typed files have **no** such valuations.

* [Ordered clauses](../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Tests.lean)
  type `let rec f _ = if f false then false else true` and refute
  every total model of that file tree. At `false`, either Boolean
  answer contradicts the equation.
  [Inversion](../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Inversion.lean)
  rejects a peer with the wrong argument type.
* [Datatypes](../../../Silmaril/Logic/Lem/Reconstruction/Language/DatatypesTests.lean)
  publish the scheme of `Loop` in `type loop = | Loop of loop`.
  On a pointed carrier, coverage gives a smaller child at every
  node, contradicting well-founded descent. An unknown field type
  and a duplicate constructor fail the formation checks instead.
* A [sized obligation](../../../Silmaril/Logic/Lem/Reconstruction/Language/Sized/Tests.lean)
  has a meaning at every width. The zero-width instance refutes it.

[Simultaneous groups](../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Thms.lean)
use the initializer hit, first matching ordered clause, or least
predicate of the whole rule operator. Premises and head arguments
share the candidate predicates and rule variables. Generated witnesses
and search modes require additional finite monomorphic evidence.
Simultaneous signatures share their parameters, size domain and ordered
dictionary prefix. [Datatype interpretation](../../../Silmaril/Logic/Lem/Reconstruction/Language/DatatypesMeaning.lean)
requires injection, coverage, record laws and well-founded descent
through the supported field positions. Other nominal wrappers need
their own traversal laws.

## Open operands

Import [Language.Scopes](../../../Silmaril/Logic/Lem/Reconstruction/Language/Scopes.lean).
For an original expression `e`, the proposition `c.Judges g ns e.val`
takes a [demand and store](../../../Silmaril/Logic/Lem/Reconstruction/Language/Common.lean)
and a lexical namespace. A demand specifies the type parameters, local
names and types, result type, size assignment and permission to use
declared backend tokens. A store holds schemes at canonical keys, class
and family registrations, and typed quotation grants. It contains no
values. A name in the store is usable only through lexical resolution.

`Demand.judges_iff` reconstructs a `Demand.Term` with the same syntax
and type. Its tree retains explicit instances and ordered, open
subtrees. `Demand.Judges.typed` forgets the
[variable guards](../../../Silmaril/Logic/Lem/Reconstruction/Language/Scope.lean)
to recover the existing expression judgment. The guards distinguish
a simple binder from a visible nullary constructor. Representation
formals and ordinary patterns have different scope rules.

The [fixed sum of rules](../../../Silmaril/Logic/Lem/Reconstruction/Language/Terms.lean)
is available recursively in every child. For example, the
[comprehension test](../../../Silmaril/Logic/Lem/Reconstruction/Language/ScopeTests.lean)
uses an outer list called `x` as the domain of a Boolean binder also
called `x`. Its result keeps both matching occurrences in order.

| Rules | Direct meaning and bridge |
| --- | --- |
| [Patterns](../../../Silmaril/Logic/Lem/Reconstruction/Language/Pattern.lean) | [Matching and first-row selection](../../../Silmaril/Logic/Lem/Reconstruction/Language/PatternThms.lean) agree with the existing pattern compiler when its tests and projections implement the given observations. Refutable patterns can be typed before a hit is known. |
| [Scalar and vector operations, records, binders](../../../Silmaril/Logic/Lem/Reconstruction/Language/Extras/Defs.lean) | [Operations and open continuations](../../../Silmaril/Logic/Lem/Reconstruction/Language/Extras/Thms.lean) use designated carriers, record laws, the selected bind and the domains actually traversed. |
| [Qualified references](../../../Silmaril/Logic/Lem/Reconstruction/Language/Qualified/Calls.lean) | [Dictionary application](../../../Silmaril/Logic/Lem/Reconstruction/Language/Qualified/Thms.lean) keeps registration order and actual size assignments. It does not infer algebraic laws from a method's type. |

## Interpreting a chosen tree

`Demand.denote` takes a value assignment for the two channels of named
symbols and interpretations of primitive observations. It can be used
as a shallow Lean function without emitting a term. To interpret the
same syntax after linking, supply `Symbols` for the lexical store.
[Store.supplies](../../../Silmaril/Logic/Lem/Reconstruction/Language/Transport.lean)
gives a unique ordinary symbol map whenever the destination supplies
the schemes. `Symbols.after` preserves both channels along an extension.
`Demand.preserves` identifies the lowered value in a later model with
direct evaluation on the original source tree. It needs data and list
laws and the local form laws used by the emission.

For the parser, source selections, loading profiles and existing
specialized proofs see [Lem coverage](lem-coverage.md). These rules use
rank-one Core types. An erased product type alone cannot certify
source tuple grouping or choose between dictionaries for different
groupings. The [shape judgment](lem-classes.md#grouping-on-original-typed-expressions)
is additional evidence.

## Signatures, instances and directives

An atomic installation has two checks. Its header determines the
publication, successor store and an indexed family of demands for
each original operand. The expression judgment applies to **every**
member of **every** family in the preceding scope.

* [Qualified.Rule](../../../Silmaril/Logic/Lem/Reconstruction/Language/Qualified/Defs.lean)
  checks class headers, instance slots, pending signatures and value
  bindings. [Construction](../../../Silmaril/Logic/Lem/Reconstruction/Language/Qualified/Realization.lean)
  proves the selector, dictionary and open body equations. The
  [tests](../../../Silmaril/Logic/Lem/Reconstruction/Language/Qualified/Tests.lean)
  distinguish equal dictionary carriers at different widths. An
  omitted method body is still typed. These rules use the live
  namespace for that check and literal widths for length instances.
* [Settings.Rule](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Defs.lean)
  distinguishes a new definition, an override, a printer and a field
  selector. [Opening](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Thms.lean)
  closes the written operand under the actual formals. A live
  replacement must agree with the preceding symbol at all assignments.
  [External obligations](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Meaning.lean)
  name the modules, quotations, format holes, sorts or carriers
  requiring interpretation. A termination setting proves no equation.
* [Family registration](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Families.lean)
  separates hidden dictionaries from constructor fields. Its
  [case law](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Cases.lean)
  requires the advertised constructor and eliminator laws, uniformly
  in the width and dictionary tuple. See also
  [pattern families](lem-pattern-families.md) for the backend-specific
  certificates and their conditions.

## From a source derivation to the three target rooms

For the two-file example, import
[Example.Realization](../../../Silmaril/Logic/Lem/Reconstruction/Language/Example/Realization.lean).
`Example.result` derives the value of `Dep.flag` and truth of
`Client.seen` in **every** source model. `Example.realizes` supplies
one checked implementation that retains the import reference.
`Example.compiled` proves the defining equations and goals in all
three induced interpretations. `Example.needs_equation` falsifies
the same compiled claim in a model agreeing on every initial symbol.

1. [Emission](../../../Silmaril/Logic/Lem/Reconstruction/Language/Emission.lean)
   decorates the chosen tree with implementations. Forgetting them
   recovers that very derivation, including every implicit instance.
   `Realized` needs data and list laws and agreement on each **used**
   extension step, at open child functions. `Permitted` separately
   justifies standalone `Lowers` by the linker's local rules.
2. [Transition](../../../Silmaril/Logic/Lem/Reconstruction/Language/Transition.lean)
   checks one actual code constructor. For definitions and fixed
   claims the saved term must equal the permitted emission. For an
   [installation](../../../Silmaril/Logic/Lem/Reconstruction/Language/Install.lean)
   the parent authorizes the operands. Its implementation must satisfy
   the header-specific laws on their emitted values. For instance,
   [fresh templates](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Emit.lean)
   get the required equation from the definitional extension.
   [Ordinary](../../../Silmaril/Logic/Lem/Reconstruction/Language/Ordinary.lean)
   constructs the emission and fresh symbol map for ordinary syntax.
3. [FileTree.lower](../../../Silmaril/Logic/Lem/Reconstruction/Language/Run.lean)
   uses the original block, scope agreement, code and applicable name
   checks. `Run` and `History` compose local transitions with the
   **same** interpretation of the intermediate signature.
   [Development.sound](../../../Silmaril/Logic/Lem/Reconstruction/Language/Soundness.lean)
   gives a matching Whole reconstruction and an independent model of
   the chosen source trees with exactly the propositions issued in order.
   `FileTree.unrealizable` excludes a run if the tree has no model.
4. [Development.targets](../../../Silmaril/Logic/Lem/Reconstruction/Language/Targets.lean)
   replaces those propositions by entailment in any of the
   [registered development rooms](../../../Silmaril/LogicGraph/Consequence/Lem/Development/Defs.lean)
   for the adapted build. The designated runtime fixes the imports.
   `History.append` and `Development.continues` preserve source laws,
   old claim lookups and a bijective model reduct on continuation.
   [Emission.equation_iff](../../../Silmaril/Logic/Lem/Reconstruction/Language/Compilation.lean)
   compares a linked term with an open source value in **any** target
   model implementing the used operations on reduct.
   `Development.compiled` turns a source proof into
   `Shallow.TargetsHold` for the actual three equation and goal lists.

### Interleaved length families

Ordinary Whole code records one fixed matrix per claim. A symbolic
width can change the type of that matrix.
[Mixed.Visits](../../../Silmaril/Logic/Lem/Reconstruction/Language/Sized/Mixed/Defs.lean)
uses the existing scheduler's route to keep each family at its
original cut and follow the entire suffix. [Visits.ready and Files.sound](../../../Silmaril/Logic/Lem/Reconstruction/Language/Sized/Mixed/Thms.lean)
give Whole matching for the kept script, exact sites and the source
model of the **full** history. [Files.targets and family_iff](../../../Silmaril/Logic/Lem/Reconstruction/Language/Sized/Mixed/Targets.lean)
interpret every admitted grounding in the chosen destination.
The [regression](../../../Silmaril/Logic/Lem/Reconstruction/Language/Sized/Tests.lean)
uses `lem_files%`, `lem_standard% … including_sizes` and `lem_size_goal%`.
Each destination reads the same two goals, false then true. Swapping
the goals admits no matching visit.

See [shallow definitions and proof macros](lem-shallow.md),
[the equation compilers](lem-link-equations.md),
[HOL4](logic-hol4.md) and [Isabelle/HOL](lem-isabelle.md) for the
native term representations and the laws required to identify
independently interpreted target symbols. All three destinations
here read **one** selection of source bodies.
