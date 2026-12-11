# Opt-in ordered associated items

One bounded `RS-AST-01` prerequisite, not an AST-family promotion. The
unchanged [#6113 pins](rust-syntax-coverage.md) apply: [Rust Reference:
associated items](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/associated-items.md), Rust 1.85.0 / Edition 2024,
stable [`proc_macro`](https://doc.rust-lang.org/1.85.0/proc_macro/),
[`syn` 2.0.98](https://docs.rs/syn/2.0.98/syn/enum.TraitItem.html), and
[`proc-macro2` 1.0.107](https://docs.rs/proc-macro2/1.0.107/proc_macro2/).

- `Grammar.parseOrderedAssociatedItemPrefix` accepts one decorated trait,
  positive trait impl or inherent impl using the **existing** header and
  disambiguation rules, then returns the untouched sibling suffix. It does
  not accept arbitrary free items or a file/module container. The normal
  item and file entries still parse function-only associated bodies.
- The ordered mode admits existing associated functions, plus unraw
  `type IDENT ;` in a trait and `type IDENT = Ty ;` in a trait impl. The RHS
  uses the exact existing type parser profile. The type member records
  the keyword, identifier, `=` when present, type AST, and semicolon. Its
  span runs from `type` through `;`; decoration is separate. Outer attrs
  attach to the next member, and inner attrs occur only at the beginning
  of the body. Associated type visibility is rejected; existing function
  visibility handling is unchanged. Inherent impls do not admit type members.
- In all three contexts, the same item macro parser accepts a supported
  simple path, `!`, and a physical group of opaque tokens. Parentheses and
  brackets require a following `;`; braces leave their following sibling
  untouched, and a standalone `;` there is not a body member. The node
  preserves the path/join punctuation, bang, delimiter spans, grouped
  children and optional semicolon. Visibility is rejected. Unraw `fn`,
  `type` and `const` commit to their productions; malformed forms do not
  fall back to macro parsing. Macro definitions are not admitted.
- Traits accept required `const N: Ty;` and defaults with `= decimal;`.
  Trait impls and inherent impls require `= decimal;`. Only inherent consts
  allow visibility. All initialized cases use the same existing type prefix
  and legacy expression prefix: the initializer must be one unsuffixed
  decimal leaf immediately followed by the item semicolon. At fixed
  expression fuel 8 the prefix consumes only the literal and leaves that
  semicolon and the original suffix. The body sequence has its own budget
  and uses the closing brace start as child EOF. The member retains its
  keyword, name, colon, type, equals (if written), literal and semicolon
  spans; no general expression, const generics or const evaluation is added.
- `parseOrderedAssociatedBodyPrefix` takes an explicit `AssociatedItemMode`
  for a brace group. `parseAssociatedMemberPrefix` handles one member after
  outer attrs have been gathered. These reuse the existing attribute
  sequence policy with the closing brace start as child EOF and one step
  per attribute or member plus a final empty step. No new recursion-budget
  policy or change to function-local parsing.
- `OrderedAssociatedBody.members` is a single source-ordered list of
  `Decorated AssociatedItem`, with constructors for functions, types,
  macro invocations and bounded constants.
  `functionsOnly` projects the existing `AssociatedBody` without reordering.
  The item entry returns the existing header carrier with that projection
  alongside the complete members. It does not turn the projection into a
  proof that the default parser accepts the mixed source. No existing
  positional carrier, `Item` constructor or legacy API signature changes.
  Exhaustive matches on the opt-in `AssociatedItem` and `AssociatedItemMode`
  need the macro, const and inherent-context cases. The independent member rule's
  function constructor now states the committed `fn` head explicitly.

`Grammar/AssociatedItem/Thms.lean` states exact member and brace-body
correspondence. The independent rules match context, punctuation, attributes,
order, fuel and suffix. They use the independent bare-macro relation and
item-terminator rules; existing visibility, identifier, attribute, type and
function prefixes are delegates. The independent const ending specifies
exact decimal and semicolon leaves; its parser proof instantiates the
existing expression precedence theorem for the untouched suffix. They do not specify all Rust head,
resolution, type-checking or expansion behavior. The opt-in head adapter is
exercised by exact mixed-source fixtures and legacy function projections.

### Header partition

`Grammar.AssociatedHead.Thms` gives independent correspondence for the
existing trait, inherent impl, and positive trait impl heads. An exact unraw
`for` selects positive trait mode. Written clauses take priority over path
arguments in choosing the generic, parameterized, or plain carrier.
Identifier-only angle-less paths remain the plain profile. A successful
initial qualification probe rejects; failure retries the original siblings
as the generic or ordinary head. A malformed `for` target or written `where`
clause does not roll back; the commitment theorems preserve the diagnostic.

The extracted head parsers start after the outer keyword and leave the body
input intact. Identifiers, types and clauses are delegated at the original
EOF (type budget `8 * eofByte + 16`, declaration and predicate list budget
`eofByte + 1`). Both facades then use the existing body parsers, with child EOF
at the start of the closing brace. Parameterized path recovery remains
**after** the body parse, preserving error priority. No admission, body
grammar, carrier layout, or local dispatch changed. Exact fixtures check
both facades and member forms rejected in the opposite mode.

### Selected rooted impl heads

`parseRootedImplHeadPrefix` and `parseRootedOrderedAssociatedItemPrefix`
opt in to an extension of the plain (no angles and no clauses) impl branch.
The selected path forms are absolute `::` followed by identifiers,
`crate::` followed by identifiers, and `self::` or leading `super::` with
zero or more additional `super::` steps followed by identifiers. The run of
identifiers must be nonempty. Neither `Self`, bare module keywords, nor
keywords in the identifier run are added. The same rule is used in inherent
self, positive trait, and positive self positions. No names are resolved.

Both entries reuse the existing type parser and header partition; only the
plain type gate changes. The independent `RootedImplNames` relation checks
the already parsed names, without parsing paths again. The header theorem
preserves the exact type AST and body input, and the plain-body handoff
preserves the selected mode, projected functions and full ordered members.
Existing generic and parameterized admission is unchanged (including already
admitted rooted examples). The old ordered entry, default item/file/module
entries and `ImplItem` layout remain unchanged. There is no local admission.

### Selected reference self types

`parseReferenceImplHeadPrefix` and `parseReferenceOrderedAssociatedItemPrefix`
select the rooted profile plus plain positive heads such as `impl Tr for &S`
and `impl Tr for &'static mut &crate::S`. The unchanged type prefix supplies
`Ty.ref` with the full byte span, optional written lifetime (including `'_`),
mutability and pointee of each reference. The chain ends at an existing
selected angle-less path. Generic clauses, `where`, type arguments, qualified
or compound pointees, trait-position references, and inherent reference impls
gain no admission. A parsed lifetime does not establish that it is declared.
The head still uses `8 * eofByte + 16` type fuel; the ordered body parser uses
the closing brace start as child EOF.

`parseReferenceImplHeadPrefix_iff` gives separate trait and self rules in the
same partition. `referenceImplHead_of_rooted` and `referenceImplHead_new_shape`
state exactly where success changes. Committed `for` and `where` errors are
not retried. The default File/Item/inline-module entries, existing opt-ins,
and local and Cell parsers remain unchanged.

The pinned probes distinguish `impl &Tr for S {}` (root parse rejects a type
in trait position) from `impl &S {}` (root parse and no-analysis accept;
metadata rejects with E0390). A mixed impl body passes pinned stable metadata.
`syn` checks nested reference shape separately; stable `proc_macro` reports
the lifetime's full source text on both tick and name even though the tokens
are distinct. These are shape and phase observations, not API parity.

### Pinned probes

Run `python3 docs/projects/compilers/rust-associated-items-probe.py` with Rust 1.85.0 and
cached exact Cargo dependencies. It measures root parse, `-Zno-analysis`,
and stable metadata separately and probes live token and pinned `syn` shapes.
Trait type defaults and inherent associated types pass the earlier two
observations but fail metadata with E0658. A declaration without a definition
in a trait impl, and written visibility on a trait type, pass root parse but
fail the later observations. Stable GATs and associated type bounds are also
outside this slice. The three macro delimiters pass stable metadata in
supported contexts with defined macros. Missing paren/bracket semicolons or
an extra semicolon after braces fail already at root parse; macro resolution
and expansion are not part of the Lean node. Rust accepts richer constant
initializers than this profile. Missing impl initializers and visibility on
trait/trait-impl constants pass root parsing but fail early checks. `const fn`
is separate: Rust accepts it in inherent impls and rejects it in traits and
trait impls after root parsing (E0379); this dispatcher does not admit
qualified function heads. Receivers, new header forms, local item dispatch,
and compiler parity remain excluded. The header probes distinguish actual
root-parse failures (missing `for` target, malformed `where`, and a reference
or projection in trait position) from bounded profile exclusions. For
example, `crate::S`, `::pkg::Tr for S` with a resolved `pkg`, and references
or qualified projections in positive impl self position can pass metadata.
Some other shapes parse but fail name resolution or metadata validation.

Lean: `lake build --wfail +Silmaril.Languages.Rust.Frontend.AssociatedItemChecks`.
