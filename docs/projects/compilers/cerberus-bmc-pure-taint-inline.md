# Cerberus BMC: pure inline occurrences in scalar taint

At pin `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`,
`backend/bmc/bmc_incremental.ml:274–314` inlines argument occurrences,
looks up `Fun` in `file.stdlib` or `IFun` in `file.impl`, then substitutes
actuals into the body and registers it at the caller's pure UID. Depth
is tracked by callee name; the error branch is not transparent.
`bmc_substitute.ml:11–74` replaces the *node* of each formal occurrence,
not its annotation or type. It relies on avoiding capture. Formals do not
become taint-map writes. At `bmc_incremental.ml:759–900`, SSA looks up that
same entry, resolves references using the caller's symbol scope, chooses
fresh local names for pattern binders, restores lexical scope at cases
and lets, and updates the entry at the same UID. The retained argument
list is renamed for display; `do_taint_pe` (`5136–5214`) follows the entry,
not that list. `Erun` uses its distinct *effect* entry before visiting the
pure return converter inside it.

`Taint.Inline.expand` reconstructs the taint-relevant expression at a
scoped occurrence. It takes already-renamed actuals, a fresh local-binder
supply indexed by (effect occurrence, pure occurrence, callee binder
path), and admission below the call-depth limit. It preserves the lexical
reference structure and recurses through sourced function bodies. The
admitted atomic arguments require no nested inline or binder processing
in the pin's initial argument pass. `walkWith` and `pureWith` keep pure
occurrence paths separate from effect-child lookup paths. The existing
`walk`/`pureAt` APIs remain path-insensitive wrappers.

The unchanged typed reader supplies the checked `conv_loaded_int` body.
The existing pin-tagged `cast-narrow` Core document supplies the reachable
standard-library and implementation bodies not present in the narrow
typed profile. These include `conv_int`, its representability test, the
unsigned `wrapI` alternative, and the signed nonrepresentable
implementation hook. The traversal does **not** discard these alternatives
using operand values: the pinned pure-if taint clause visits all arms.
Runtime type annotations erased in the Core document are not recovered;
they do not drive this taint projection. The document is not a capture of
the BMC prepared UID table or proof of that table's runtime body lookup.

`Transfer.pure` proves the complete pure traversal commutes with any
empty/union-preserving atom transformation, including all map writes at
renamed binders. `Transfer.watch` specializes it to following one load or
checking that its contribution is absent. `walk_literal_pair` proves the
effect-level equality scaffold combines its computed left operand with a
clean literal, then passes the combined set to the tuple pattern. In the
actual reader, both bound slots inherit the union, even though the
literal is clean when evaluated on its own. These are compositional
results with explicit successful subcomputations, not a universal
admission theorem about `selectSuffix` and the installed upstream map.

The receipt regression reconstructs calls through the two nested
comparisons, both branch stores, and the return wrapper. It checks clean
literal inputs, the load atom at both equality results and all eight
comparison binders, a fresh return-converter binder carrying the last
load atom, and the independent raw and projected control relations.
It also checks that skipping a required fresh name fails, and changing
integer actuals removes the guard taint. Chosen local names and the
occurrence paths standing in for pure UIDs are synthetic, not new
observations. The remaining bridge is from the pin's actual scoped
UID/SSA maps and prepared library lookups to this occurrence interface,
including fresh/disjoint local names and accepted call-depth facts.
Parent scope and translated condition/SAT provenance are separate.
