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

## Checks

```sh
lake build --wfail +Silmaril.SSA.LambdaRTL.ModuleTranslation.Checks
make check CHECK_TARGETS='+Silmaril.SSA.LambdaRTL.ModuleTranslation.Checks'
```
