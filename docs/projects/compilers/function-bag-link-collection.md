# Relational linking and the FunctionBag adapter

Import `Silmaril.Semantics.Linking.Relational.Defs` for the generic definitions or
`Silmaril.Semantics.Linking.Relational.Thms` for their laws. `LinkRel Left Right Out` is
`SetRel (Left × Right) Out`, with independent types and universes for both inputs and the
output. A client can supply an abstract `LinkRel` directly or project dependent witness
proposals with `ofWitnesses`. `ofWitnesses_iff` gives its membership rule and
`ofWitnesses_mono` orders proposals by inclusion. [Definitions](../../../Silmaril/Semantics/Linking/Relational/Defs.lean) · [Theorems](../../../Silmaril/Semantics/Linking/Relational/Thms.lean)

Supply port and footprint maps separately from the linking relation. For example, intersect
`objectLink` with `comap portLink leftPorts rightPorts outPorts` and with
`comap footprintLink leftFootprint rightFootprint outFootprint`. Each observation can have
its own input and output types. `comap_iff` gives the rule for checking a triple,
`comap_mono` orders observation relations by inclusion, and `comap_inf` distributes a fixed
triple of maps over intersection. The heterogeneous example checks that object admissibility,
ports and footprints can each rule out an outcome. This interface also fits call graphs or
trees, named-port CFGs, object-file syntax, and ELF roles with distinct input and output
types. FunctionBag is the concrete adapter in this slice. [Generic examples](../../../Silmaril/Proofs/Semantics/Linking/Relational/Examples.lean)

## Collection judgments

`foldFrom` uses a heterogeneous `LinkRel Item State State` and a supplied initial state.
Each input can have a separate type from the common intermediate and final states.
`foldFrom_mono` preserves inclusion in the step relation. The collection judgments below
use `BinaryLink A`, the homogeneous specialization of `LinkRel`.

| Input | Judgment | Coherence |
| --- | --- | --- |
| List | `listLink` gives a right-associated relational fold with an unchanged singleton and no empty outcome. `listFold_pair` invokes the binary relation once on a two-element list. | `listFold_perm_iff` characterizes agreement across every permutation by relational associativity and commutativity. |
| Multiset | `multisetLink` accepts any ordering with exactly the supplied counts. | `multisetLink_coe_iff` recovers the outcomes of each representative when the permutation laws hold. |
| Set | `supportLink` accepts any finite list whose members are exactly the supplied set. | `listFold_support_iff` adds relational idempotence for agreement across all multiplicities. `supportLink_multiset_iff` then recovers the outcomes of every multiset with that support. |

`Idempotent` means that linking an object to itself admits exactly that object. This gives
`listFold_dedup` in combination with the permutation laws. The existential multiset and set
judgments are defined for any binary link. Their outcomes can exceed those of a particular
representative when coherence fails. The addition example retains multiplicity at the
multiset level. Support linking can use extra copies to attain a sum unavailable at particular
counts. [Theorems](../../../Silmaril/Semantics/Linking/Relational/Thms.lean) · [Generic examples](../../../Silmaril/Proofs/Semantics/Linking/Relational/Examples.lean)

`linkRel_lattices`, `witnessProposals_lattice` and `relation_lattices` use Mathlib's powersets,
pointwise lattice of witness proposals and lower interval of subrelations of a fixed ceiling.
Joins collect alternatives and meets keep shared alternatives. The monotonicity theorems enlarge
the supplied link or witness relation. Exact support is a fixed input to each judgment. The
maximum example changes the outcome by adjoining a larger input. The Boolean example joins
two associative single-valued graphs and obtains a join that fails both properties.
[Theorems](../../../Silmaril/Semantics/Linking/Relational/Thms.lean) · [Generic examples](../../../Silmaril/Proofs/Semantics/Linking/Relational/Examples.lean)

## FunctionBag

`PackedBag` pairs a `Shape` with its existing dependently typed `Bag`. The adapter fixes ABI,
effect, body and residual types across the inputs and outputs, and takes one `LinkPolicy` for
the whole fold. `appendBags` collects the two inputs' payloads. `binaryLinkOf` applies the
generic witness projection under a valid combined-cut guard, and `binaryLink_iff` characterizes
exactly the outputs of `LinkWitness.flattenBag` for that guard. `binaryLink_output_valid` follows
from landed flattening validity. The unrestricted relation top can admit duplicated owner slots,
which the witnessed graph excludes. The checked cross-owner example uses an ordered inventory,
so its reverse schedule cannot produce the same exact bag. Operational coverage, ABI handoff
and obligations spanning several placements remain with the client. The fixed-cut
cross-vocabulary lift acts at a different interface. [Landed FunctionBag](https://github.com/hiloopai/silmaril-lean/pull/5652) · [Cross-vocabulary lift](https://github.com/hiloopai/silmaril-lean/pull/5746) · [Adapter theorems](../../../Silmaril/Semantics/FunctionBag/LinkCollection/Thms.lean) · [Adapter examples](../../../Silmaril/Proofs/Semantics/FunctionBag/LinkCollection/Examples.lean)

## Reproduction

```bash
modules=(
  Silmaril.Semantics.Linking.Relational.Defs
  Silmaril.Proofs.Semantics.Linking.Relational.Basic
  Silmaril.Semantics.Linking.Relational.Thms
  Silmaril.Proofs.Semantics.Linking.Relational.Examples
  Silmaril.Semantics.FunctionBag.LinkCollection.Defs
  Silmaril.Semantics.FunctionBag.LinkCollection.Thms
  Silmaril.Proofs.Semantics.FunctionBag.LinkCollection.Examples
)
targets=()
for module in "${modules[@]}"; do targets+=("+$module"); done
lake build --wfail "${targets[@]}"
make check CHECK_TARGETS="${targets[*]}"
for module in "${modules[@]}"; do
  LEAN_NUM_THREADS=1 SILMARIL_REPLAY_MODULE="$module" \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit
done
```
