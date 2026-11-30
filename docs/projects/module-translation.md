# Typed module translation and linking

A body family assigns a Lean type of bodies to each function signature in a
chosen vocabulary. An interface fixes the named type, state, import, and
definition declarations. Each definition slot determines both its symbol and its
body's signature. A module supplies a body at each slot and offers a dependent
lookup by name. Type names and state names have separate namespaces. Imports and
definitions share a namespace, with uniqueness checked by
`Interface.WellFormed`. This profile represents one declaration per symbol.
[Definitions](../../Silmaril/Semantics/ModuleTranslation/Defs.lean) ·
[Theorems](../../Silmaril/Semantics/ModuleTranslation/Thms.lean)

## Translation and its evidence

- `B ⟶ C` relates source and target syntax at each signature. `Module.rel`
  applies that relation at every slot of an identical interface. Its composition
  law assembles the chosen intermediate bodies into a single intermediate
  module. A syntactic witness records membership of a proposed pair.
- `Alignment.Checked` validates a proposed source-to-target slot selection
  for one entry. It checks interface well-formedness, holds type and state
  declarations fixed, and requires each reachable row to match the renamed
  symbol, exact signature, and ABI. A supplied contract check compares the
  required and provided contracts in that order. Its semantic interpretation
  must show that the provider admits every required call and meets the required
  guarantees. At a reached definition the selected body pair must also be in
  the syntactic relation. The row check
  reflects when signature and ABI equality and the contract and body tests are
  decidable. A source row can go unmatched outside the checked set.
- `Function.ReachCertificate` establishes reachability within the supplied
  graph using the existing reflexive-transitive closure. The execution adapter
  projects actual source steps to paths in this graph. This includes indirect
  targets and unresolved transfers when the execution model can take them. A
  static graph certificate alone supports claims about its graph.
  [Function relations and coverage](function-relations.md)
- `Execution.sim` builds the existing `OpSim` with membership of the active
  source row as an invariant. The adapter proves entry matching, step coverage,
  and local proofs for steps, observations and undefined behaviour using the
  reached row checks. Every admitted source step is matched by a finite target
  path from each related target state. Every admitted source finite observation
  has a target occurrence in the shared observation alphabet. The target
  occurrence is existential per source occurrence. This direction transfers
  possible source undefined behaviour to possible target undefined behaviour.
  Target-to-source refinement, progress, divergence and ordered effect traces
  require the corresponding semantics and proofs.
  [Operational simulation](../../Silmaril/Semantics/Operational/Policy/Thms.lean)

The λRTL fixture uses an acyclic region's exit label and argument as the
observation. Its execution adapter uses the checked λRTL/lexical λSSA agreement
under `NoClobber`. The reflected row example checks a lowered definition at its
renamed symbol and rejects a wrong ABI and a missing import.
[Lean checks](../../Silmaril/SSA/LambdaRTL/ModuleTranslation/Checks.lean) ·
[Agreement theorem](../../Silmaril/SSA/LambdaRTL/Thms.lean)

## Tagged families and linking

For a fixed signature vocabulary the objects are body families and the homs are
pointwise `SetRel`s. The Lean category uses the existing diagonal, composition
and associativity. Each hom has the pointwise inclusion order and complete
lattice. Horizontal composition is monotone in both arguments. These laws
give the mathematical locally posetal 2-category, with a unique 2-cell for
each inclusion. The Lean API exposes the category, hom orders and monotonicity.

The binary coproduct in this category is the pointwise tagged sum. The graph
injections and `desc` satisfy both restriction equations and uniqueness.
The induced map preserves identity and composition, is monotone, and commutes
with the injections. If an IR renames or weakens bodies, supply the body maps
at the unchanged signatures and show that each related pair stays related
after those maps. `Respects.tagged` combines these hypotheses and the induced
map is the graph of the two maps acting on their own branches. The coproduct
compares alternative syntax at each signature. Symbol resolution, placement,
import discharge, and execution feedback each require separate linking
evidence.

A `LinkSpec` supplies a relation on two inputs and an output for each
admissibility witness chosen by the client. Its existential projection
records which triples have at least one witness. To bound all accepted outcomes
by a semantic relation, prove the bound for each witness
(`LinkSpec.rel_le_iff`). Associativity for an actual linker would require
agreement on intermediate visibility, resolution, placements and open ports,
and on the execution interpretation of any feedback or initialization that it
introduces. An empty-module identity requires neutral placement and preserved
visibility. The existing FunctionBag kernel checks exact cross-owner resolution
and collective placement, then flattens under the selected witness. In
recursive RVSDG and cyclic λRTL, feedback and plugging already have their own
semantics.
[FunctionBag kernel](https://github.com/hiloopai/silmaril-lean/pull/5652) ·
[RVSDG partial linking](../../Silmaril/SSA/RVSDG/Interprocedural/Runtime/Recursive/PartialLink/Thms.lean) ·
[λRTL packet linking](../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Link/Thms.lean)

## Cross-vocabulary translation on a fixed cut

`CrossVocabulary.Syntax` specifies a sort vocabulary and two families indexed by
ordered input and output profiles. One family carries declaration payloads such
as ABI and contract evidence, and the other carries bodies. An arrow specifies a
sort relation and two supported relations on dependent pairs of a profile and
its payload. `Profile.rel` lifts the sort relation position by position and
preserves both arities. Its lift preserves composition exactly because the type
witnesses at independent positions assemble into one middle profile.

Arrow identities and composition use the `SetRel` diagonal and composition.
The body composite uses one middle profile and body, and the declaration
composite uses one middle profile and declaration. Inclusion compares all three
relations, and composition is monotone in both arguments. Forgetting the
declarations and bodies gives a functor to Mathlib's `RelCat`. A sort map can be
taken from a typed renaming such as MLIR's `Signature.Hom.sort`; its graph lifts to
the graph of the induced profile map. Given dependent body and declaration maps,
`Arrow.graph` constructs the corresponding syntax arrow. `Arrow.graph_along`
recovers the existing body graph after `BodyFamily.reindex` along the profile map.
On an unchanged interface, `Fiber.module_rel_diagonal` specializes the test to
`Module.rel`. An institution comorphism also needs a signature functor and
natural sentence and model transport satisfying the satisfaction condition.
[Definitions](../../Silmaril/Semantics/ModuleTranslation/CrossVocabulary/Defs.lean) ·
[Theorems](../../Silmaril/Semantics/ModuleTranslation/CrossVocabulary/Thms.lean) ·
[MLIR signature maps](../../Silmaril/SSA/MLIR/Signature/Defs.lean) ·
[Institution comorphisms](../../Silmaril/Logic/Institution/Morphism.lean)

`BagShape` fixes the ordered owner/slot IDs, symbols, closed wires, import and
export cut records, and type and state names. `Bag.rel` checks the actual
declared type or state sort at each named slot and the declaration payload at
every port. A definition checks its body and declaration at the same two
profiles. Equality of the cut preserves where a wire goes. ABI-correct
handoff along that wire, import replies, state interpretation, cut validity,
and effect or residual coverage require client evidence.
`BagShape.ofFunctionBag` enumerates `Shape.members` by position, attaches the
specified definition symbol to each `FunctionId`, and retains the wires and
each port's cut and symbol. `Bag.ofFunctionBag` reads each body at its original
member ID and passes full import and export rows to the typed port elaborators.
Aliases retain distinct export slots. Residuals, effect coverage, validity, and
placement evidence stay with the original bag and its witnesses.
[Call-component cuts](../../Silmaril/Semantics/CallComponent/Defs.lean) ·
[FunctionBag kernel](https://github.com/hiloopai/silmaril-lean/pull/5652)

A composite of whole-bag relations supplies one actual middle bag and therefore
is included in the whole-bag lift of the composite arrow. The reverse inclusion
requires the declaration and body witnesses at each definition to share their
middle profile. `Bag.rel_comp_of_graph` guarantees that when the first sort
relation is the graph of a function. Type, state, and port witnesses already
compose at a common slot, and freely assembled rows form the middle bag.
If the client imposes additional constraints across rows, such as ABI checks
between a wire and its endpoints, it must show that the assembled witnesses
satisfy them.

Above a fixed sort relation, `Arrow.Over` has the product complete lattice of
its two supported relations. Bottom admits no declaration or body pairs while
retaining the fixed sort relation. Top allows all pairs at related profiles.
Joins act pointwise. The bag lift of a join can mix alternatives across rows
or between a definition's declaration and body. A union of whole-bag relations
chooses one alternative for the whole bag.
With varying bases, inclusion additionally compares the sort relations.
These laws are for ordered carriers, with no permutation or linking quotient.

The arithmetic fixture starts from a valid two-owner `FunctionBag.Bag` with two
ambient exports and compiles its typed view.
Its 8-bit increment lowers to nested lexical lets with a constant and
addition. Its 16-bit square lowers an isolated arithmetic region to an inner
lexical let with multiplication. The source family contains all typed
`Arith.Block` values at single-result profiles and is empty at other result
arities. The compiler is total on that family and the bag theorem checks
every row. The fixture also rejects a wrong export ABI and exhibits two
individually composable relations with incompatible middle profiles. The
existing `Block.toLambdaSSA_hasType` supplies target typing.
`Block.toLambdaSSA_eval_iff` separately gives the exact per-block return for
every typed input. The bag graph theorem establishes syntactic membership.
[Lean checks](../../Silmaril/SSA/MLIR/Arith/ModuleTranslation/Checks.lean) ·
[Arithmetic typing and evaluation](../../Silmaril/SSA/MLIR/Arith/Thms.lean)

## Coordination with the institutions and IR adapter audit

`BodyFamily.reindex` precomposes with a function on signature indices. It is a
contravariant reindexing functor on the body categories, with strict
identity/composition, monotonicity and preservation of the tagged
construction. A forward translation of a specific type system still has to
supply its type and profile maps and preserve typing and interpretation.
For example, reuse MLIR's existing typed dialect signature morphism and
lambda-SSA's type-former APIs. Mapping a signature may identify types or
profiles, which affects symbol identity and any intended exact lookup law.
A total or Grothendieck construction over a chosen base of typed interfaces
requires a functorial or pseudofunctorial restriction of the actual modules,
relations and interface evidence along its arrows. An equipment additionally needs vertical maps and
compatible horizontal cells with the required restriction and extension
structure. The fixed-fiber laws here establish only the reindexing of body
families along index functions.
[MLIR signature category](../../Silmaril/SSA/MLIR/Signature/Defs.lean) ·
[SSA types](../../Silmaril/SSA/Isotope/Types/Defs.lean)

| Existing representation | Evidence to align in the adapter audit |
| --- | --- |
| Function decomposition and FunctionBag | Declare a map from scoped IDs or slots to typed declarations, with separate alias and visibility conventions. Preserve exact entry, extent, provenance, effects, and ABI handoff evidence. A snapshot of ELF extents or regions supplies candidate bodies and residual material. A typed link additionally needs resolution, relocation and placement, coverage, and calling-convention proofs. |
| λSSA and RTL | Reuse typing contexts and exit signatures and the existing SSA-form RTL translations. Fix calling convention, register and memory state, and the effect and observation profile before lifting an RTL proof. The fixture covers only the lexical and overwriting readings of an acyclic body with a shared observation. |
| RVSDG | Reuse typed ports, captures, globals and recursive definitions in `Omega` and `ModuleRegion`. Identify which imports and exports are cut ports and preserve initialization order, state tokens, and recursive call outcomes under any named view. |
| MLIR | Reuse `FuncOf` and its named ordered module table. Record any additional dialect-specific symbol scope, region signature, or global/state semantics before flattening it to this interface. |

The institutions work needs the category of admissible signature maps and
the variance of sentence and model transport. Agree on observations and
contract satisfaction first, then prove the satisfaction condition and
naturality for the selected morphism or comorphism. Reuse the existing
`ClassicInstitution` or room functor and its map API.
[Institution definitions](../../Silmaril/Logic/Institution/Defs.lean) ·
[RTL translations](../../Silmaril/Machine/RTL/Thms.lean) ·
[RVSDG modules](../../Silmaril/SSA/RVSDG/Interprocedural/Defs.lean) ·
[MLIR modules](mlir-function-modules.md)

The datetime bag already checks the relocated `computeYMD` call through the
`validJulianDay` return and preserves the open `datetimeError` port. For a
typed adapter, reuse the existing binding, state handoff, and ordered memory
trace proofs. Agree on a typed view of the i64-to-C-int contract and on the
open port before extending coverage to the caller's prefix and continuation.
The ordered datetime institution supplies a separate SQL outcome model. A
bridge to it needs host replies, clock and timezone behaviour, statement cache,
and error observations.
[Datetime bag and call cut](https://github.com/hiloopai/silmaril-lean/pull/5673) ·
[Ordered datetime observations](https://github.com/hiloopai/silmaril-lean/pull/5620)

## Profiled syntax and semantic ceilings

The syntax interface is `SetRel A B` on the chosen artifact types.
`BodyFamily` uses it at each signature, `Module.rel` lifts it to modules
at a common interface, and `LinkSpec` uses it at a linking boundary for
each placement or resolution witness. A candidate or checker supplies
membership `(a, b) ∈ R`. Choose the interpretation and observations
separately to obtain a semantic ceiling `V` on the same pairs.
For a profile `P`, a syntactic relation `R` is sound on `P` when
`P ⊓ R ≤ V` and complete on `P` when `P ⊓ V ≤ R`. Both together give
equality after restriction to `P`. These are inclusions in Mathlib's
`SetRel` lattice. A join is sound exactly when each branch is sound, and
a meet is complete exactly when each component is complete. Smaller
relations preserve soundness and larger ones preserve completeness.
[Lattice laws](../../Silmaril/Semantics/TranslationCeiling/Thms.lean)

The top relation is always complete and is sound exactly when `P ≤ V`.
The bottom relation is always sound and is complete exactly when
`P ⊓ V = ⊥`. A class of permitted checkers is nontrivial for `P` and
`V` when one permitted sound relation accepts a pair in `P`. With
`P = ⊤` the witness relation itself must be nonempty. With unrestricted
relations, nontriviality is equivalent to `P ⊓ V ≠ ⊥` because `V`
is an available witness. For a restricted class, the witness must
belong to that class. This property depends on the chosen interpretations,
profile and checker class, including when `V` comes from a comorphism.
[Extremal and nontriviality laws](../../Silmaril/Semantics/TranslationCeiling/Thms.lean)

At a fixed signature, the body relations of the typed module translation
carry this lattice pointwise. Inclusion is a 2-cell between parallel
relations. Mathlib supplies the relational identities, associativity and
monotonicity of horizontal composition. A profiled composition needs one
middle artifact witnessing both syntactic legs and their profiles. For
`ObservationRefines`, the outer run premise must give both leg premises,
and the observations produced by the first middle interpretation must be
included in those consumed by the second, at that artifact and scenario.
To include memory effects or ordered events in the guarantee, the
interpretations and the middle comparison must carry those observations.
[Typed module translation](../../Silmaril/Semantics/ModuleTranslation/Thms.lean) ·
[Profiled composition](../../Silmaril/Semantics/TranslationCeiling/Thms.lean)

When rules depend on a placement or resolution witness `w`, intersect the
relations at `w` before projecting that witness away. The intersection
of the separate projections can accept a pair using two different
placements. A conversion is sufficient when it transports the checks and
their semantic premises to a common witness.
[Witness projection law](../../Silmaril/Semantics/TranslationCeiling/Thms.lean)

An institution comorphism transports sentences forward and reduces models
backward. With fixed artifact-to-sentence and artifact-to-model
interpretations, `satisfactionCeiling` expresses the target model
satisfying the translated source sentence. Under composition, the first
leg interprets the second leg's reduct of the same target model. An
independently interpreted middle artifact can serve as the witness when
its model agrees with that reduct on the second leg. Under a signature
morphism, the sentence map and model reduct commute with the
comorphism by `sen_map` and `mod_reduct`. Artifact interpretations used
across signatures must respect those maps. Satisfaction transport yields
a logical guarantee. To obtain an operational guarantee, an adapter must
prove that satisfaction by the interpreted reduct entails the chosen
observation inclusion for each admitted run. The relational inclusions
above and the institution comorphisms have their own composition laws.
[Satisfaction ceilings](../../Silmaril/Logic/Inst/TranslationCeiling/Thms.lean) ·
[Institution API](../../Silmaril/Logic/Inst/Core/Thms.lean)

### Relation sandwiches

A relation sandwich stores a required relation `L` and an allowed relation
`U` over the same typed artifact pairs. A candidate `R` is compatible when
`L ≤ R ≤ U`. Increasing precision enlarges `L` and shrinks `U`. The ambient
complete lattice retains both endpoints, including when a pair in
`L \ U` witnesses a conflict. Precision joins combine lower bounds by
union and upper bounds by intersection. Consistent sandwiches have binary
and nonempty meets. Two consistent sandwiches have a common refinement
exactly when each lower bound lies below the other's upper bound, in which
case the ambient join is their least common refinement. A separate map
collapses every inconsistent sandwich to one greatest element.
[Bounds and laws](../../Silmaril/Semantics/RelationSandwich/Thms.lean)

Intersecting both endpoints with `P` retains the information on the profile.
A validity relation `V` coexists with the sandwich there when the lower bound
is sound for `V` and the upper bound is complete for `V` under the original
profiled judgments. Soundness under an additional premise `H` uses the
profile `P ⊓ H`. The positive and negative presentation uses
`E = L` and `D = Uᶜ`, or the relative complement inside `P` on a profile.
Consistency corresponds to disjointness, and refinement to inclusion in
both evidence relations. [Evidence laws](../../Silmaril/Semantics/RelationSandwich/Evidence.lean)

The Boolean example marks an equal pair and a distinct pair while leaving
another equal pair unknown. The positive evidence is sound for equality
even though it lacks reflexivity. The union of two equivalence predicates
on three elements can fail transitivity. The SQLite example uses the pinned
rounding function and checks its good and stale proposals against the pure
bitvector denotation from #5719.
[Equivalence checks](../../Silmaril/Semantics/RelationSandwich/Checks.lean) ·
[SQLite checks](../../Silmaril/Elf/Corpus/SqliteLeaves/TranslationCeiling/SandwichChecks.lean)

### Choosing an interpretation

- An **operational** ceiling can use `ObservationRefines`. For every
  admitted scenario, every finite source observation must have a matching
  target observation. The alphabet specifies which return values, state or
  trace events the comparison preserves.
  [Observation relation](../../Silmaril/Semantics/TranslationCeiling/Defs.lean)
- A **denotational** ceiling compares the interpreted values or computations.
  Fix the relation on denotations and the treatment of partiality and effects
  on both sides. The SQLite ceiling requires a successful target decode and
  equality of pure, total bitvector functions on every input.
  [SQLite denotation](../../Silmaril/Elf/Corpus/SqliteLeaves/TranslationCeiling/Defs.lean)
- An **executable model** supplies computed outputs or traces. An adequacy
  theorem connects those results to the chosen operational or denotational
  observations under its premises. For x86, `Returns.intro` turns a successful
  `Machine.Execution.run` for the given number of retirements followed by a
  returning step into a finite return witness. A finite test establishes a
  result for the tested input and budget. Fuel exhaustion describes that
  bounded execution attempt.
  [Machine steps](../../Silmaril/X86/Ext/Machine.lean) ·
  [Return witness](../../Silmaril/X86/Ext/SymExec.lean)

### SQLite rounding leaf

`bodyMatch` compares the decoded LEA/AND/RET expression to the proposed
register IR. `contractMatch` runs the existing checker with the proposed
request, including its ABI, relocation and byte-template checks. Both
operate on the same source proposal and function object. A changed LEA
displacement still decodes with the corresponding IR but fails the
contract check. A stale IR fails the body check even when the contract
check passes.
[Syntactic relations](../../Silmaril/Elf/Corpus/SqliteLeaves/TranslationCeiling/Syntax.lean) ·
[Existing checker](../../tools/sqlite-leaf-check/README.md)

The same intersection of syntax checks is sound for both
`denotationCeiling` and `returnCeiling`. The altered LEA can satisfy
the denotational ceiling with its matching IR. For the transfer to the
machine, `denotation_inf_contract_le_returnCeiling` requires the checked
contract as well. It combines executable decoding and bitvector
normalization with the existing `function_returns` theorem under the
admitted call premises.
[Ceiling theorems](../../Silmaril/Elf/Corpus/SqliteLeaves/TranslationCeiling/Thms.lean)

The source evaluates the bitvector expression on the low 32 bits of RDI.
At a fixed load bias, each admitted call has executable body bytes at
the entry, RIP at that entry, and a valid SysV return slot. Its target
observation is EAX from a finite machine return to the supplied exit.
This gives a return for each admitted call because the source expression
always evaluates. The ceiling's implication is vacuous when there is no
admitted call, so `callProfile` requires at least one. The modular
bitvector model makes no claim about calls outside those premises. The
replay checks the pinned corpus symbol and span, installs its bytes and
a return word, and witnesses the return of 16 from input 9. This admitted
call witnesses nontriviality for the class containing the implemented
joint checker. Top is unsound on this same profile. The stale IR predicts
8 for that call, and the machine return is uniquely 16. The joint checker
is incomplete on the profile because changing the contract identifier
leaves the operational interpretation intact.
[Ceiling theorem](../../Silmaril/Elf/Corpus/SqliteLeaves/TranslationCeiling/Thms.lean) ·
[Replay](../../Silmaril/Elf/Corpus/SqliteLeaves/TranslationCeiling/Checks.lean)

An external DASL tactic can supply a candidate body and contract over a
resolved artifact and use the reflected predicates to check the pair.
Connecting it requires decoding its evidence, resolving the artifact
identity and any shared placement, and connecting its success verdict
to the predicates. The executable checks and the operational theorem
are available as separate imports.

## Checks

```sh
lake build --wfail +Silmaril.SSA.LambdaRTL.ModuleTranslation.Checks
make check CHECK_TARGETS='+Silmaril.SSA.LambdaRTL.ModuleTranslation.Checks'
lake build --wfail +Silmaril.Semantics.TranslationCeiling.Thms \
  +Silmaril.Logic.Inst.TranslationCeiling.Thms +Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Checks
SILMARIL_REPLAY_MODULE=Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Checks \
  lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
```

```sh
lake build --wfail +Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Thms \
  +Silmaril.SSA.MLIR.Arith.ModuleTranslation.Checks
make check CHECK_TARGETS='+Silmaril.SSA.MLIR.Arith.ModuleTranslation.Checks'
for mod in Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Defs \
  Silmaril.Proofs.Semantics.ModuleTranslation.CrossVocabulary.Basic \
  Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Thms \
  Silmaril.SSA.MLIR.Arith.ModuleTranslation.Checks; do
  SILMARIL_REPLAY_MODULE="$mod" lake env lean tools/compiler-explorer/Replay.lean || exit
done
```
