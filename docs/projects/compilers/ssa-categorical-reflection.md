# Categorical reflection for LambdaSSA and LetIter

**Standard LambdaSSA and historical exact LetIter fail categorical reflection.**
Each public witness combines universal validity with inequivalence at the
original typed endpoints. Both model classes use `Type 1` objects,
`Category.{0}` homs, typing coherence, a central unit, and equality-induced
tensor comparison in strong Elgot Freyd models.

- LambdaSSA's `flatRequest_valid_and_arrow_ne_moved` uses the singleton Unit
  input and Unit exit and the signature with one Unit-to-Unit request. The
  request can have any interpretation admitted by `Valid`. The two regions
  move its binding across a two-label CFG. Their arrows are distinct in
  standard `Paper.TypeCategory`, whose `ofRegion_eq_iff` recovers `Paper.Eqv`.
  [Typed witness and theorem][ssa] · [Model class][ssa-valid] · [Quotient equality][ssa-quot]
- LetIter's `directAbort_valid_and_not_equiv` uses two effectful Unit-to-empty
  instructions indexed by `Bool`. The endpoints have empty free and bound
  contexts, result type Unit, and effect upper bound `true`. The independent
  purity test is `false`. `RepairedLocallySmallValidity` requires primitive
  interpretations to respect that test. The endpoints satisfy this validity
  predicate and fail exact `LocallyNameless.Equiv`.
  `directAbort_ofTerm_eq_sequencedAbort` equates them in the categorical API.
  [Typed endpoints][iter-defs] · [Witness theorem][iter] · [Model class][iter-valid]

For categorical equations on a fixed small LetIter signature, import
`Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms`. This is the
recommended default entry point for the empty free context and arbitrary
bound contexts. `Intrinsic.CategoricalEquations.setoid`, `Class`, and `ofTerm`
specialize the existing abort-sequencing quotient. `ofTerm_eq_iff_valid`
characterizes equality by validity on intrinsic endpoints without supplying
typing derivations. `related_of_equiv` and `ofTerm_eq_of_equiv` reuse proofs
from the historical exact relation. [Categorical equation API][iter-api] · [Existing quotient][iter-quot]

For a named free context `Γ` over any name type, import
`Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Thms`. Its `Named.setoid`,
`Class`, and `ofTerm` are the same abort-sequencing quotient at `Γ`. `Named.Valid`
quantifies the same locally small model class, with typing coherence over the
name type. At `Ctx.nil` both agree definitionally with the API above (`class_nil`,
`valid_nil_iff`). The signature stays small, and the purity test and effect bound
stay independent and arbitrary.
- `sound` holds at every `Γ`. `complete` and `ofTerm_eq_iff_valid` assume
  `AllSlotsVisible Γ`: native lookup reaches every slot, so no slot is anonymous
  or shadowed. `ofTerm_eq_iff_valid_nameIndexedSlots` discharges the premise for
  contexts named by insertion position.
- `closeTerm` moves the slots of `Γ` behind the bound context, producing a
  term of the empty-free-context API at `closedCtx Γ β`. Types and effect bounds
  are unchanged. Up to the canonical environment isomorphism `closeEnvIso`,
  denotations are unchanged too (`denote_closeTerm`). `closeClass`,
  `ofTerm_closeTerm_eq` and `valid_closeTerm` carry classes and validity across at
  every `Γ`.
- With names that address every slot (`SlotNames`), `reopenTerm` is an exact
  inverse. `termEquiv` and `classEquiv` identify the named terms and classes
  with the closed ones. `ofTerm_eq_iff_closeTerm` and `valid_iff_valid_closeTerm`
  give the comparison in both directions under `AllSlotsVisible Γ`.

[Named equation API][iter-named-api] · [Closing and reopening][iter-named-closing]

Hidden (anonymous or shadowed) slots are settled by
`Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Visible.Thms` and
`….Named.Hidden.Thms`, for the unchanged `Named.Valid`.
- `visibleCtx Γ` keeps each slot that lookup selects, once, oldest first, with
  its type. Lookup, exact typing and the repaired equations transfer between
  `Γ` and `visibleCtx Γ` on the same raw terms (`hasType_of_lookup`,
  `abortEquiv_of_lookup`, `visibleTermEquiv`, `visibleClassEquiv`).
- At every `Γ`, named class equality is validity at the factored context
  (`ofTerm_eq_iff_valid_toVisible`). Validity there implies validity at `Γ`
  (`valid_of_valid_toVisible`).
- The converse, and completeness at `Γ`, hold when every hidden slot's type
  has a pure inhabitant in `Γ` (`HiddenSlotsInhabited`,
  `complete_of_hiddenSlotsInhabited`, `valid_iff_valid_toVisible`). Such
  terms fill the absorbed slots in place of names (`NamedContext.fill_abortEquiv`).
- The condition cannot be dropped. `Named.Hidden` takes one anonymous slot of
  type `empty` and purity test `false`. `inl ()` and `inr ()` are valid there
  (`valid`): absorbed as a bound variable, the slot lets empty initiality
  equate them. Their classes differ (`ofTerm_ne`), because the equations at
  that context are those of the empty context, where interaction-tree
  evaluation separates the injections. Validity therefore does not reflect
  along the projection that drops an empty-denotation slot
  (`not_valid_toVisible`).

Whether `Named.setoid` is complete for hidden slots whose types have no pure
inhabitant but are not empty, for example base types, is not settled.
[Factored context][iter-named-visible] · [Hidden empty slot][iter-named-hidden]

For a quotient that is complete for the unchanged `Named.Valid` at every free
context and name type, import
`Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Ambient.Thms`.
- `ambientSetoid` relates two terms when their closings have equal classes in
  the empty-free-context quotient at the full `closedCtx Γ β`. Hidden slots
  stay there as bound variables. The relation is the existing abort-sequencing
  relation on the closings (`ambient_iff_abortEquiv`). It is a separate setoid:
  `Named.setoid` and `Named.Valid` are unchanged.
- `ofTermAmbient_eq_iff_valid` is soundness and completeness at every `Γ`.
- The model classes coincide. A model is typing coherent for a name type
  exactly when it is for anonymous contexts (`NamedContext.typingCoherent_iff_empty`):
  a judgment in the empty context over `Empty` is one over `ν`, with the same
  environment object and denotation. So every model admitted at `Γ` is
  admitted for the closed judgment, and `Named.valid_iff_closeTerm_eq` holds at
  every `Γ`.
- `toAmbient` migrates named classes, and `ofTermAmbient_eq_of_equiv` migrates
  historical derivations. With every hidden slot inhabited, in particular with
  every slot visible, the two quotients agree (`toAmbient_injective`). At the
  hidden empty slot the migration is strict (`Hidden.not_toAmbient_injective`).
  `ambientClose_injective` embeds ambient classes in the closed classes.
[Ambient quotient][iter-named-ambient]

For exactly typed LambdaSSA regions over any `TypeFormers`, import
`Silmaril.SSA.Isotope.LambdaSSA.Complete.Thms`. This is the recommended default
for new callers. It re-exports LambdaSSA syntax and typing, and the aggregate
`Silmaril.SSA.Isotope.LambdaSSA.Thms` does not import it.
- `Complete.Eqv` is the opt-in `WithCaseBind.WithBinaryLetReturn` closure with
  every instruction treated as effectful, so callers give no purity annotation.
- `Complete.Typed Φ Γ L`, `setoid`, `Class` and `ofRegion` give its quotient on
  exactly typed regions at capture `Γ` and ordered exits `L`.
- `eqv_iff_valid` (type codes and instructions in `Type`) and `eqv_iff_valid₁`
  (type codes in `Type 1`, instructions in `Type`), with `ofRegion_eq_iff_valid`
  and `ofRegion_eq_iff_valid₁`, are completeness for the unchanged `Valid`.
  `valid_of_eqv` and `sound` hold at every universe.
- `eqv_iff_closure` and `eqv_iff_closure₁` show the closure gives the same
  relation at every purity annotation at those universes.
- `eqv_of_paper` and `ofRegion_eq_of_paper` include the legacy default
  `Paper.Eqv`. `Complete.Example.paper_lt_complete` shows the inclusion is
  strict, using the witness above.
- `Complete.Example.ofRegion_swap_eq_braid` is a nonfree example over `Card`. The
  returned swap, typed through `4 = 2 × 2`, and the swapping destructure region,
  typed through `4 = 1 × 4`, have equal classes. The proof is a direct
  derivation by `WithBinaryLetReturn.return_let₂`, which moves a return under a
  binary let.
- `freeCode_eqv_iff` and `freeCode_ofRegion_eq_iff` identify `FreeCode` with the
  case `τ = Ty κ`.

`Paper.Eqv` is not redefined and stays incomplete: it cannot move the request
across the CFG in the witness above. Its quotient and every existing name keep
their meanings. [Complete relation][complete] · [Examples][complete-example]

For the free type codes `Ty κ`, the older facade
`Silmaril.SSA.Isotope.LambdaSSA.FreeCode.Thms` is kept unchanged. It re-exports
LambdaSSA syntax and typing.
- `FreeCode.Eqv` is the opt-in `WithCaseBind.WithBinaryLetReturn` closure with
  every instruction treated as effectful.
- `FreeCode.Typed Φ Γ L`, `setoid`, `Class` and `ofRegion` give its quotient on
  intrinsically typed regions at capture `Γ` and ordered exits `L`.
- `eqv_iff_valid` (`κ : Type`) and `eqv_iff_valid₁` (`κ : Type 1`), with
  instructions in `Type`, and `ofRegion_eq_iff_valid`, `ofRegion_eq_iff_valid₁`
  are completeness for the unchanged `Valid`. `sound` holds at every universe.
- `eqv_iff_closure` and `eqv_iff_closure₁` relate the facade to the closure at
  any purity annotation.
- `eqv_of_paper` and `ofRegion_eq_of_paper` migrate derivations of the legacy
  default `Paper.Eqv`. The converse fails: `FreeCode.Example.paper_incomplete`
  reuses the witness above, whose two regions have equal free-code classes.

The facade states nothing for other type formers; use `Complete` for them.
[Free-code relation][free-code] · [Legacy witness][free-code-example]

The theorem covers the full term grammar at every common endpoint bound `e`.
The primitive purity test `pe` is independent of `e`. No top effect is
assumed. The repaired characterization `abortEquiv_iff_repairedLocallySmallValidity`
mentions no effect bound, and neither the closed characteristic model nor the
`CategoricalEquations`, `Named` and `Ambient` APIs use `OrderTop`. An exactly
typed term is an endpoint at any bound above its structural effect, for
example its own effect (`HasEffect.inferred`). `HasType.hasTypeEffect_top` is
only a convenience when the order has a top.
`defaultReflection_iff_abortSequence` identifies the law needed for the
historical exact relation to reflect validity across these fibers. It assumes
no top either: each sequencing witness is typed at its scrutinee's own effect.
For named free contexts with hidden slots, use the `Named.Ambient` API above.
[Repaired completeness][iter-repaired] · [Exact relation criterion][iter-criterion]

The remaining entry-let errata gap is the product-destructuring counterexample
to the unary `WithEntryLet` repair. The same typed pair is separated by that
repair and derived by the sound `WithBoundEntryEta` extension. Completeness
of a repaired LambdaSSA quotient still requires reflection from a coherent
free model at all typed input and ordered-exit interfaces.
[Thesis region errata][errata] · [Product separation][product] · [Once-bound soundness][bounded]

## Singleton coordinates for exact LambdaSSA regions

The contextual closure of the existing `WithPhaseUniformity` and
`WithBoundEntryEta` seeds supplies guarded unit η and is sound for `Valid`.
`pack_eq_iff` identifies its equations at arbitrary typed input contexts and
ordered exit lists with equality of packed singleton arrows. It binds every
branch argument once, including inside nested CFGs, then packs inputs as a
product and exits as a tagged sum. Under the same model assumptions,
`denoteFunctor_map_packedBoundArrow` gives native denotation in those
coordinates, and cancellation recovers equality at the original interface.
[Joined presentation][phase-bound] · [Denotation comparison][exact-pack]

The chosen guarded iterator supplies fixpoint, naturality, codiagonal and
strength. The opt-in `WithInstructionFreeUniformity` closes the joined
seeds under a typed inference rule. Its commuting premise is an equation
in the same native closure. `project_eq_iff` recovers that premise from
quotient equality, and `iterate_of_square` proves uniformity for arbitrary
quotient steps when the state map has an instruction-free return
representative. Those representatives may use projections, case and abort.
Their denotations are images of value maps in every model quantified by
`Valid`. The closure's `pack_eq_iff` still applies at every exact input and
ordered-exit interface. [Native closure][uniformity-defs] · [Quotient law][uniformity-law] · [Joined instance and soundness][uniformity-instance]

The full structural inclusion would still need coverage of every central,
copy- and discard-preserving quotient arrow. The existing `Valid` quantifier
also permits a chosen value category. `WithInstructionFreeUniformity.Values`
uses the certified-return subcategory with every instruction marked impure.
It has the exact guarded unit and products, finite coproducts preserved by
the faithful inclusion, and uniformity for every chosen value map and
commuting quotient square. [Chosen values][chosen-values]

`valueDistributive_iff` and `distributorReturns_iff` reduce value-side
distributivity exactly to instruction-free return representatives for the
guarded map `X × (A + B) → (X × A) + (X × B)` at arbitrary types.
`distributorReturn_rewrite_of_unpack` reduces the explicit `distributorTerm`
candidate to one instance of moving an outer product destructure into a
term return. The joined case-return and branch-binding equations handle
the arms. With a representative, the inclusion has all the strong
Elgot Freyd fields, central unit and shared tensor required by `Valid`.
`denote_eq_of_valid` applies the original quantifier at `Type 1` type
objects and a `Type` instruction signature, conditional on unrestricted
`RegionTypingCoherent`. `eqv_of_valid_of_packed_readback` states the remaining
readback comparison at arbitrary exact inputs and ordered exits. [Chosen value theorems][chosen-values-law] · [Exact model class][ssa-valid]

`WithInstructionFreeDestructure` adds the schematic product-return rule
for instruction-free bodies at exactly typed singleton inputs. Its seed
soundness derives central diagonals from the shared tensor comparison
already quantified by `Valid`. The least closure keeps the same
instruction-free uniformity inference. `distributor_return` supplies the
representative at arbitrary retained and summand types. The chosen value
category therefore has distributivity, strong Elgot Freyd structure,
central unit, and shared tensor without an extra representative
hypothesis. In this opt-in presentation `denote_eq_of_valid` takes
unrestricted region-typing coherence at the exact advertised universes.
Its `ObjectLift` presentation supplies the required object universes for
small type codes. [Seed and soundness][destructure-return] ·
[Chosen model][destructure-model] · [Object lift][destructure-object-lift]

`TypingCoherent.freeCodes` and `RegionTypingCoherent.freeCodes` prove that
the original exact denotation graphs are functional over the free type
codes `Ty`. The proof compares both actual witnesses to a common typing.
It constructs pure maps on the value and label contexts, proves the
constructor squares, and applies `CfgDenotesAt.map_of_slot_squares` to
the entry and rows of each nested CFG. At identical external contexts,
the comparison maps are equality transports and can be canceled.
[Common exact typing][common-typing] · [CFG comparison][cfg-slot-squares] ·
[Typing coherence][free-codes-coherence]

This discharges the chosen model's `RegionTypingCoherent` premise for
`Ty` both at the advertised universes and via `ObjectLift` for small codes.
The general application of `Valid` ranges over arbitrary type formers,
which can identify different product or coproduct codes. It still needs a
comparison for those algebras or a realization through free codes that
preserves and reflects the native arrows of interest. Packed readback is
also required for reflection. [Exact model class][ssa-valid] ·
[Chosen model][destructure-model]

Over arbitrary type formers, typing coherence is a real restriction on
models, beyond the failure of the common-typing proof. `Card` reads codes as
finite cardinalities, so the code `4` is both `2 × 2` and `1 × 4`. Its
standard model sends `n` to `Fin n` and uses Mathlib's product and sum
equivalences, with computations in the Kleisli category of `Part`. The model
has `Valid`'s exact universes, every instance it requires and the shared
tensor comparison. The signature has no instructions. `swapTerm` destructures
the newest variable and returns its components swapped. At input `[4]` and
result `4`, its two typings denote different arrows. On input `1`, the
`2 × 2` reading returns `2` and the `1 × 4` reading returns `1`.
`not_forall_regionTypingCoherent` shows that the statement of
`RegionTypingCoherent.freeCodes` fails for these codes, at `Valid`'s binder
list. `Valid` therefore excludes this model, and a completeness proof over
arbitrary type formers must establish coherence of the chosen model itself.
[Cardinal counterexample][cardinal-coherence]

`Task.witnessReadback` states a sufficient premise about the chosen model
alone. At every type algebra, input context and ordered exit list, every
exact region witness must equal the packed arrow under the input record and
exit comparisons. The packed arrow depends only on the region and its
interface. `regionTypingCoherent_of_witnessReadback` therefore derives
coherence of the chosen model at arbitrary type formers.
`eqv_iff_valid_of_witnessReadback` gives the iff between `Eqv` and the
unchanged `Valid` at the advertised universes, with no free-code or
generation hypothesis. Over free codes, `witnessReadback_of_packedGeneration`
derives the premise from `Task.packedGeneration`. The premise is open: its
proof needs the chosen-model counterpart of every packing equation, nested
CFGs included. [Witness readback][witness-readback]

Packed readback in this chosen model now reduces to a syntactic statement.
The chosen model interprets its own quotient by `denoteFunctor`. Both that
functor and the identity preserve the chosen terminal maps, projections,
diagonal, injections, whiskering and feedback, and they agree on primitives.
By the generation universal property they agree on every generated arrow.
`readback_of_generated` therefore equates a generated packed arrow with
native denotation through the chosen input product and ordered exit
coproduct isomorphisms, at any universes over free codes `Ty`.
`eqv_iff_valid_of_generated` gives the checked iff between the opt-in `Eqv`
and the unchanged `Valid` for such endpoints at the advertised universes.
`eqv_iff_valid` gives it for every exactly typed pair from the open premise
`Task.packedGeneration`. That premise says every packed arrow is generated,
and it mentions no model. Small codes still use the separate `ObjectLift`
transport. [Generated readback][destructure-readback]

`pack_unpacked` shows that packing inverts `unpacked Γ L q`, which decodes
the tagged exit to its ordered label and substitutes the input record built
from `Γ`. Generation is invariant under `Eqv`, so every region equivalent to
the unpacking of a generated singleton satisfies readback at any capture and
ordered exit list. `eqv_iff_valid_of_unpacked` gives the iff for such
regions. In the fixture, a dispatcher at capture `[A + B]` with exits
`[A, B]` and a nonempty one-label feedback CFG around it are both generated,
by the copair of two tagged injections and by `Generated.iterate`.
`loopRegion_eqv_iff_valid` states the iff for this pair at every pair of
free codes. The existing guarded-fragment generation lemmas assume other
opt-in seeds, so the constructor induction behind `Task.packedGeneration`
remains open. [Unpacked generation][destructure-unpacked] ·
[Fixture][destructure-unpacked-example]

The opt-in `WithInstructionFreeDestructure.WithPairReturns` adds only
`Paper.WithPairReturns.Step` to the destructure seeds. That rule says
`returnOnce (pair a b) ≈ pairSequence a b`: evaluate `a`, then `b` in the
original context. The checked obstructions show that unary fusion and the
case/unary join do not derive it. This note does not claim the destructure
closure fails to derive it. The rule holds in every model of the class, so
the extension is sound for the unchanged `Valid`, and `pack_eq_iff`, the
chosen model and generated readback carry over. `pack_singleton` holds in
every presentation of the least closure. At one capture and one exit, the
packed arrow is the record's second projection, the region, and the exit
tag. The pair trees `PairCallTerm` have constructor values or primitive calls
on them as leaves, and their returns are generated. Hence
`eqv_iff_valid_of_pairCall` gives the iff for every pair of such returns. In
the interaction-tree model, the generated `(poll x, query x)` runs `poll`
first and agrees with no query-first run. Multi-variable captures and the
remaining term formers are still open. [Pair returns][pair-returns] ·
[Term generation][pair-generation] · [Effect order][pair-order]

Packed composition now reaches arbitrary captures. In every presentation of
the least closure, at every capture `Γ` and ordered exit list `L`,
`pack_let` gives `pack (let₁ a r) = retain a ≫ pack r`. The arrow `retain a`
copies the record of `Γ` and evaluates `a` once on the copy, and `retain_eq`
writes it as the diagonal followed by the untagged packed return of `a`.
`pack_weaken` precomposes the first projection for a new newest capture.
`pack_head` handles regions that read only the newest capture, and
`pack_newestPair` handles returning the two newest captures. The proofs
compare at the original interface by once-bound η, input repacking, exit
decoding and product β, and keep the record spine exact. In the destructure
closure, a call on `X` followed by a call on `Y`, at capture `[Y, X]`, is
generated in both orders. `eqv_iff_valid` gives the iff for the pair. With
the opt-in pair rule, `eqv_iff_valid_of_captureCall` holds for every pair
tree of calls on captured variables at an arbitrary capture.
[Let composition][let-composition] · [Two captures][let-two-captures] ·
[Capture calls][capture-calls]

Product destructuring also composes at arbitrary captures. In every
presentation, `pack_destructHead` shows that destructuring the newest product
capture is the inverse associator of the record followed by the packed body at
the two exposed fields. `generated_unassociate` shows that this associator is
generated by `associate_eq_pair`. A computed scrutinee additionally needs the
region `let₂-bind` rule `BinaryLetBind.Step`, which evaluates the scrutinee
once. Its checked `Step.denotes` holds in every model. The separate opt-in
`WithPairReturns.WithBinaryLetBind` adds only that rule, and it is sound for
the unchanged `Valid`. There, `pack_let₂` gives `retain a ≫ unassociate ≫
pack r`, and generation is closed under `let₂`. The fixture destructures
`(p X, q Y)` at capture `[Y, X]` and returns `(b, (a, X))`. It and its
explicitly sequenced form are both generated, and the iff with `Valid` holds
for them. Computed `inl`/`inr` returns, `case` and `abort` remain open.
[Destructure][let2-destructure] · [Binding closure][let2-closure] ·
[Fixture][let2-example]

Computed injections and empty elimination also compose at arbitrary captures.
In every presentation, `pack_headExits` gives the packed arrow of a region
that reads only the newest capture, at any ordered exit list. The existing
`WithConstructorSequencing` admits only constructor-normalizing operands. The
separate opt-in `WithBinaryLetBind.WithSumSequencing` instead adds exactly
three rules at any exit index:
`denote_inl_boundReturn_sequencing`, `denote_inr_boundReturn_sequencing` and
`denote_abort_boundReturn_sequencing`. Each evaluates the operand once, and
each is already checked in every model. The extension is therefore sound for
the unchanged `Valid`. Generation is closed under computed `inl` and `inr` and
under `abort` at any exit. `eqv_iff_valid_of_captureSum` covers returned trees
of calls, pairs, injections and empty eliminations on captured variables. In
the fixtures, the injected pair of calls on `[Y, X]` and an empty-typed call
eliminated through the second of two exits are each derived equal to their
once-bound forms. Both forms are generated, and the explicit packed composites
retain the operand once. `case` dispatch and nonempty CFGs remain open.
[Sum composition][sum-composition] · [Sum closure][sum-closure] ·
[Capture sums][sum-capture] · [Fixtures][sum-example]

Case dispatch composes at arbitrary captures and ordered exits. In every
presentation, `pack_caseHead` factors a case on the newest sum capture as the
chosen distributor of the capture record, `P × (A + B) → P × A + P × B`, followed
by the exact copair of the packed arms at `P × A` and `P × B`. The distributor
is used forward; generation obtains it as the inverse of the codistributor
copair. `generated_pack_br` covers a branch to any exit. The native
`caseInl`/`caseInr` and value-substitution laws do not bind a computed
scrutinee, so the separate opt-in `WithSumSequencing.WithCaseBind` adds only
the existing Fig. 19 conversion `Paper.WithCaseBind.Step`, which is sound in
every coherent model by `step_denotes`. `pack_case` then retains the scrutinee
exactly once, distributes, and copairs the arms. Generation closes every
CFG-free region over capture-sum terms: branches, unary and binary let, and
case. `eqv_iff_valid_of_caseRegion` gives the iff with `Valid` for those
regions. Local CFGs, `unit`, term-level let and case, and calls on computed
arguments remain open. In the fixture, an effectful `pick` on the newest
capture selects between an arm that calls `emit` and leaves through exit `1`
and an arm that returns the older capture through exit `0`. It is derived equal
to its bound form from the two equal packed factorizations.
[Case composition][case-composition] · [Case closure][case-closure] ·
[CFG-free regions][case-region] · [Fixture][case-example]

Returned terms are generated by induction on `Tm.HasType`, at any capture.
The base closure of every presentation already derives the returns of a call
on a computed operand, term-level `let₁` and term-level `case`
(`WithAdministrativeReturns.let₁_op`, `let₁_let₁`, `let₁_case`). `unit` is the
unpacked singleton return `br 0 (inl unit)`, reached by native `caseInl` and
value substitution. No inherited rule moves a term-level `let₂` out of a
return, so the separate opt-in `WithCaseBind.WithBinaryLetReturn` adds exactly
`let₁ (let₂ a b) (br i 0) ≈ let₂ a (let₁ b (br i 0))` at any exit. That
equation is `denote_let₂_boundReturn_fusion`, which holds in every model, so the
extension is sound for the unchanged `Valid`. Each former evaluates each
subterm once, in order. `generated_pack_term` covers every exactly typed term,
and `eqv_iff_valid_of_terms` gives the iff for any two returned terms. With
branches at any exit, `generated_pack_cfgFree` covers every CFG-free region
with arbitrary terms, giving `eqv_iff_valid_of_cfgFree`. Only local `cfg`
regions remain open. In the fixtures, a returned case on an effectful `pick`
with an `emit` arm and an older capture, and a returned binary let that swaps
a pair of `emit` calls on a computed operand, are each derived equal to their
region forms.
[Term generation][term-generation] · [Binary-let return closure][term-closure] ·
[Fixtures][term-example]

Local CFGs compose at arbitrary captures and ordered exits without a new rule.
The native CFG laws (`cfgZero`, `cfgBrExit`, `cfgBrLocal`, `cfgOutward`), the
one-block CFG η and the feedback uniformity of `Paper.Eqv` do not relate an
`n`-block CFG to one loop. The guarded table-packing seed `Pack.table`, already
in the joined seeds and covered by `valid_of_eqv`, does: it identifies a
nonempty table at one capture and one exit with one feedback label around the
ordered captured dispatcher. In every presentation, `pack_cfg_table` packs
`cfg e (n + 1) b` at capture `Γ` and exits `L` to that table at capture
`P = packedInputType Γ` and exit `D = packedExitType L`. It keeps the local
labels of the destructured once-bound entry and rows and tags only their outer
exits. `pack_cfg` then gives
`pack (cfg R he hb) = cfgEntryStep he ≫ exactCopair (𝟙 D) (iterateSum
(orderedDispatch P D (ofFn R) (cfgRowStep hb)))`. The entry step and each
row step retain their record, run the packed entry or row beside it, keep `P`,
and apply `cfgRoute`. That map sends a local label to `inr (P, tag)` and an
outer exit to its ordered tag in `D`. The dispatcher is the iterated distributor
and copair of the rows in label order. `generated_pack_cfg` closes generation
under CFGs of any arity, nested CFGs included, from the entry and row
hypotheses alone; the zero-block case is native `cfgZero`. In the fixture, at
capture `[A]` with exits `[A]`, the entry jumps to row 0, row 0 forwards its
parameter to row 1, and row 1 leaves with the capture. The fixture is generated,
derived equal to `br 0 (var 0)` by native rewriting, and satisfies the iff with
`Valid` against every endpoint with a generated packed arrow.
[CFG composition][cfg-composition] · [Fixture][cfg-example]

Combining the two, every exactly typed region is generated in the opt-in
`WithCaseBind.WithBinaryLetReturn` closure. `generated_pack_region` is proved
by induction on `Region.HasType`. It uses term generation for every term, packed
composition for branches, unary and binary let, and case, and the CFG step for
local CFGs of any arity with arbitrarily nested CFGs in the entry and rows.
Hence `eqv_iff_valid` holds for every exactly typed pair, with no generation or
`Task` premise: `Eqv pe Γ r s L ↔ Valid hr hs`. Its scope is exactly
that closure, at free codes `Ty κ` with `κ : Type 1` and instructions in
`Type`. This theorem does not cover arbitrary `TypeFormers`; the witness-readback
theorem below does, at the same universes. The defaults are unchanged.
The corollaries relate a nested CFG, whose single outer block is a two-row CFG
that exits from its second row, and the two-row fixture above to any exactly
typed endpoint, with no premise.
[Completeness][complete] · [Nested CFG][complete-example]

The object lift is now generic over presentations. `Values.Presented.ObjectLift`
lifts the chosen model of any presentation with an instruction-free distributor
return. Only the objects move to `Type 1`; the homs stay the same. The lift
preserves the value inclusion, tensor, coproducts, iteration and the ordered
exit coproduct. `regionDenotes_iff` transports every structural region
derivation, including nested CFGs, and `denote_eq_of_valid_original` instantiates
the unchanged `Valid` there and returns to the original denotations. The
destructure `ObjectLift` modules are now its instance. For the binary-let-return
closure, `eqv_iff_valid_small` gives `Eqv pe Γ r s L ↔ Valid hr hs` at small
free codes `Ty κ` with `κ : Type` and instructions in `Type`, with no premise.
It also covers the nested and two-row corollaries. Arbitrary `TypeFormers` at
small universes are covered by the witness-readback theorem below. [Generic lift][generic-object-lift] · [Small codes][complete-small]

The cardinal swap is coherent in the chosen model, unlike the finite-set
model. In any model, a witness of `swapTerm` through `4 = A × B` is the
second projection of the input record, then the product comparison at `A × B`,
the swap of the factors and the inverse comparison at `B × A`. The finite-set
model has different comparisons at `2 × 2` and `1 × 4`. In the chosen model of
every presentation with the distributor fact, the comparisons are identities.
The chosen swap is also the class of the literal braid region at every
decomposition. Hence every witness equals the same arrow, and
`swap_witnesses_eq` holds for any two witnesses. This covers the final
`WithBinaryLetReturn` closure, whose distributor fact is
`binaryLetReturn_distributorReturns`. The obstruction is therefore a property
of the finite-set model, not of the syntax quotient.
[Chosen swap][witness-cardinal]

The same mechanism gives a reusable per-witness step at arbitrary type
formers. `RegionReadback p hr f` says that the chosen-model witness `f` is the
packed arrow of the region, through the input record and ordered exit
comparisons. Two witnesses with readback at one typed region are equal
(`eq_of_regionReadback`). For a `let₂` witness at any decomposition `A × B` of
the scrutinee code, readback of the scrutinee and body witnesses gives
readback of the `let₂` witness (`regionReadback_let₂`). It uses `pack_let₂`,
the chosen diagonal, the chosen inverse associator, which is the class of the
literal unassociate region, and the exit tag. `let₂_witnesses_eq` equates two
`let₂` witnesses through different decompositions once their subwitnesses read
back. `regionReadback_let₁` is the unary case. These steps assume no typing
coherence, free codes or generation. Readback for terms, `br`, `case` and
nested CFGs is still open, so chosen-model coherence at arbitrary type formers
is not claimed. [Witness steps][witness-steps]

Readback now holds for every exact term witness and every CFG-free region,
at arbitrary type formers. It holds in the chosen model of every presentation
with the distributor fact and the five opt-in rules of the final
`WithBinaryLetReturn` closure. `regionReadback_term` inducts on the exact
term witness. Each former is rewritten by its existing presented equation to
unary or binary let over a region that reads only the newest capture, or to
region case:

- variables: weakening and the record projections;
- calls: the administrative call rule;
- term let and binary let: the administrative and return-fusion rules;
- computed pairs: the pair-return rule and the newest-pair return;
- injections and empty elimination: sum sequencing;
- `unit`: the unpacked tagged unit;
- `case`: the administrative case rule and `pack_case`.

The chosen comparisons are identities or the literal injections. The chosen
pairing, associator and right whiskering are literal regions. The chosen case
dispatch on a record agrees with the literal distributor followed by the exact
copair on both whiskered injections (`caseHead`). A branch to any exit of any
ordered exit list reads back from its argument (`regionReadback_br`).
`regionReadback_cfgFree` covers every CFG-free region witness, and
`cfgFree_witnesses_eq` makes the exact denotation graph functional there.
`binaryLetReturn_cfgFree_witnesses_eq` states this for the final closure. No
coherence, free-code, generation or abstract readback premise is used.
[Term and CFG-free readback][witness-term]

Local CFG witnesses now read back as well. `regionReadback_cfg` takes the
entry and row readbacks of an exact nonempty CFG witness, with the local label
family that witness chose, at any capture and ordered exit list. It compares
the witness with `pack_cfg`:

- arrows out of a record beside a packed exit sum are determined by the
  whiskered exit tags;
- the packed route after the ordered exit encoding is the chosen local/outer
  label split, distributed over the record;
- the chosen contextual loop is transported along the label encoding by
  `iterateChosen` naturality and iso-uniformity;
- each packed row step is the chosen loop step on that row's collective
  restriction.

The empty table reduces to its entry by native `cfgZero`. Hence
`regionReadback_region` covers every exact region witness, including nested
CFGs, and `regionTypingCoherent` makes the chosen model of every presentation
with the distributor fact and the five opt-in rules region-typing coherent at
arbitrary type formers. For the final closure, `binaryLetReturn_eqv_iff_valid`
gives `Eqv pe Γ r s L ↔ Valid hr hs` at `T : Type 1` and `Ψ : Type`, for
arbitrary `TypeFormers`, exact inputs and ordered exits, with the unchanged
`Valid` and no premise. Defaults are unchanged.
[Region readback and reflection][witness-region]

Small universes are covered too. `binaryLetReturn_eqv_iff_valid_small` gives
the same iff with type codes and instructions in `Type`, for arbitrary
`TypeFormers`. The generic `Values.Presented.ObjectLift` instantiates the
unchanged `Valid` in the object lift of the chosen model, using its
arbitrary-type-former coherence, and transports the exact `RegionDenotes`
witnesses back. Per-witness readback of the original denotations then
concludes; no free-code or generation premise is used. The regression
`cardSwap_eqv_iff_valid` instantiates it at the nonfree small codes `Card`. It
relates the returned swap, typed through `4 = 2 × 2`, to the swapping
destructure region, typed through `4 = 1 × 4`. [Small universes][witness-small]

```sh
lake build --wfail \
  +Silmaril.SSA.Isotope.LambdaSSA.Typing.Common.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.CfgReadback.SlotMaps.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.Cardinal.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Cardinal.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Term.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Region.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Region.Small.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.EntryLet.Obstruction.Categorical.Validity.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.ObjectLift.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.WitnessReadback.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Unpacked.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.ITree.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.Capture.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Cfg.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Complete.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.ObjectLift.Denotation.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Complete.Small.Thms \
  +Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.FreeCode.Example.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Complete.Example.Thms \
  +Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Validity.Thms \
  +Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Model.Default.Thms
```

[ssa]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/EntryLet/Obstruction/Categorical/Validity/Thms.lean
[ssa-valid]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/Reflection/Defs.lean
[ssa-quot]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Category/Singleton/Thms.lean
[iter-defs]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Empty/Validity/Defs.lean
[iter]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Empty/Validity/Thms.lean
[iter-valid]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Category/Model/LocallySmallValidity/Defs.lean
[iter-api]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Thms.lean
[iter-named-api]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Named/Thms.lean
[iter-named-closing]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Category/Model/NamedValidity/Thms.lean
[iter-named-visible]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Named/Visible/Thms.lean
[iter-named-hidden]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Named/Hidden/Thms.lean
[iter-named-ambient]: ../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Named/Ambient/Thms.lean
[complete]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Complete/Thms.lean
[complete-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Complete/Example/Thms.lean
[free-code]: ../../../Silmaril/SSA/Isotope/LambdaSSA/FreeCode/Thms.lean
[free-code-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/FreeCode/Example/Thms.lean
[iter-quot]: ../../../Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic/Defs.lean
[iter-repaired]: ../../../Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic/Model/Thms.lean
[iter-criterion]: ../../../Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic/Model/Default/Thms.lean
[errata]: https://github.com/imbrem/thesis/blob/09a691746691c4871e45fa2dd601f5efa13f4556/papers/isotope/ERRORS.md#entry-let-sequencing-for-regions
[product]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Comparison/Thms.lean
[bounded]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Thms.lean
[phase-bound]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/Thms.lean
[exact-pack]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/ExactPacking/Thms.lean
[uniformity-defs]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/Uniformity/Defs.lean
[uniformity-law]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/Uniformity/Thms.lean
[uniformity-instance]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/Thms.lean
[syntax-coherence]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/StructuralValues/Freyd/Iteration/Coherence/Thms.lean
[chosen-values]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/Values/Defs.lean
[chosen-values-law]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/Values/Thms.lean
[destructure-return]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Thms.lean
[destructure-model]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Thms.lean
[destructure-object-lift]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/ObjectLift/Thms.lean
[destructure-readback]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Thms.lean
[destructure-unpacked]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Unpacked/Thms.lean
[destructure-unpacked-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Unpacked/Example/Thms.lean
[pair-returns]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/Thms.lean
[pair-generation]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/Generation/Thms.lean
[pair-order]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/Generation/ITree/Thms.lean
[let-composition]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/LetComposition/Thms.lean
[let-two-captures]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/LetComposition/Example/Thms.lean
[capture-calls]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/Generation/Capture/Thms.lean
[let2-destructure]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/LetComposition/Destructure/Thms.lean
[let2-closure]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/Thms.lean
[let2-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/Example/Thms.lean
[sum-composition]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/LetComposition/Sum/Thms.lean
[sum-closure]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/Thms.lean
[sum-capture]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/Capture/Thms.lean
[sum-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/Example/Thms.lean
[case-composition]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/LetComposition/Case/Thms.lean
[case-closure]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/Thms.lean
[case-region]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/Region/Thms.lean
[case-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/Example/Thms.lean
[term-generation]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/WithBinaryLetReturn/Term/Thms.lean
[term-closure]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/WithBinaryLetReturn/Thms.lean
[term-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/WithBinaryLetReturn/Example/Thms.lean
[cfg-composition]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/LetComposition/Cfg/Thms.lean
[cfg-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/LetComposition/Cfg/Example/Thms.lean
[complete]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/WithBinaryLetReturn/Complete/Thms.lean
[complete-example]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/WithBinaryLetReturn/Complete/Example/Thms.lean
[generic-object-lift]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/Values/Presentation/ObjectLift/Denotation/Thms.lean
[complete-small]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/WithBinaryLetReturn/Complete/Small/Thms.lean
[common-typing]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Typing/Common/Thms.lean
[cfg-slot-squares]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Categorical/Coherence/CfgReadback/SlotMaps/Thms.lean
[free-codes-coherence]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Categorical/Coherence/FreeCodes/Thms.lean
[cardinal-coherence]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Categorical/Coherence/Cardinal/Thms.lean
[witness-readback]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/WitnessReadback/Thms.lean
[witness-steps]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Witness/Thms.lean
[witness-cardinal]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Witness/Cardinal/Thms.lean
[witness-term]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Witness/Term/Thms.lean
[witness-region]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Witness/Region/Thms.lean
[witness-small]: ../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Witness/Region/Small/Thms.lean
