# Checked bidirectional translation

[Defs](Defs.lean) defines the executable language. [Thms](Thms.lean) proves
that both translations recognize exactly the two images of the same valid
node lists. `inverse` gives both literal syntax round trips. Empty lists
are units. Concatenation translates piecewise, with failure absorbing on
either side. This is composition of code tables. Execution uses first-match
PC lookup, so concatenation can shadow entries or resolve missing targets.

## Automatic domain

Each marker has length 1 through 15 and an exclusive end below 2^64.
Targets and immediate operands are unsigned 64-bit naturals. Each marker
encodes one of the following actions.

* Set RAX, or add an immediate modulo 2^64 to RAX or RDI.
* Load one byte at RDI into RAX with zero extension.
* Store AL or the eight bytes of RAX at RDI in little-endian order.
* Jump directly, branch when AL is nonzero, or return through the
  interpreters' abstract caller linkage.

The complete encodings in `Node.vex` and `Node.codec` specify the accepted
temporary numbering, widths, unique offsets, statement order, fallthrough
and return suffix. Recognition compares every field after reconstruction.
Even equivalent alternative spellings, extra declarations, mixed bodies,
indirect transfers, helper calls and flag operations are rejected.
`rejectV` and `rejectC` characterize failure. This is a translation of
interpreter syntax. It does not certify provenance from machine bytes,
unique addresses, target closure, termination or memory safety.

## Observations

`Step f` compares next PCs, returns and errors at a marker. `Program.append`
and `run` lift such proofs for any register projection and arbitrary
interpreter syntax. `preserves` discharges the local obligations automatically
for either accepted translation at every PC, fuel, layout, guest and caller
state. The projection retains eight data registers and initializes Codec
flags to zero. Lazy flags, scratch cells and final RIP are outside the
observation. Caller equality includes bytes and event history. Memory faults
and exhaustion survive unchanged, missing PCs lose their address, and other
VEX faults project to unsupported. Errors carry no partial state.

## Variable instruction counts

[Relation](Relation.lean) allows any register relation, including a predicate
on decoded flags. `Macro B R limit` requires a local proof for every related
input at each boundary PC in B. Each VEX attempt must match a path of one
through `limit` actual Codec attempts, with identical next PC and caller
state at the next boundary, or matching return or projected error.
Intermediate PCs may lie outside B. `single (simulation h)` constructs
this certificate for every automatic pair. `splitReturn` proves a two-step
padding/return example for any register relation and entry PC.

`aligned` compares the actual interpreters at every VEX fuel n and some
Codec fuel m between n and limit times n, including exhaustion. `transports`
uses the upper bound for success. `reflects` uses the Codec success budget
unchanged for VEX. Thus existence of a successful finite run agrees.
`roundV` and `roundC` compose these laws through a shared intermediate
program and related initial states. Final registers are related through
a common witness. The laws require neither syntactic identity nor
termination of arbitrary programs. They do not equate arbitrary unaligned
fuel cuts or infer local certificates for arbitrary code.

[Packets](Packets.lean) separately composes the existing broader checked
Length and Codec translations in both orders. Both stages must succeed.
These named-entry laws transport successful observations with at least one
extra fuel unit for split returns. They make no syntax or fault claim.

## Sequential composition and symmetric bounds

[Transition](Transition.lean) represents one interpreter attempt as either
a continuation with a PC, registers and caller state, or a terminal return
or fault. `continueAt` and `absorb` specify sequential composition.
`identity` and `assoc` give its monoid laws. `walkAdd` maps addition
of budgets to sequential composition. `identityRelated` and `compose`
show that related transitions compose, including across different code
tables chosen for successive phases. `acceptedMoves` supplies this
relation for the actual steps of every accepted pair. `vExecute` and
`cExecute` recover the original interpreters by mapping an unfinished
walk to exhaustion.

`Blocks B R a b` allows each related boundary input to choose positive
budgets up to a VEX attempts and b Codec attempts. Terminal results
absorb unused budget. Continuing endpoints must agree on PC and caller,
satisfy R and re-enter B. Internal states need not correspond.
`reverseChunks` swaps the machines, bounds and relation arguments.
`terminal` transports any halt or fault within the opposite bound times
the source fuel. The proof uses strong induction on source fuel and
persistence of terminal results, including when the source stops inside
a chunk. Reversal reuses this proof.

* `terminates` compares existence of a finite halt or fault.
* `successfulV` and `successfulC` compare actual successful executions
  with budgets b times the VEX fuel and a times the Codec fuel respectively.
* `outcomes` compares terminal outcome sets for any observations agreeing
  on related results. `executionSets` compares the original interpreters
  over all finite budgets, which also include exhaustion at zero fuel.
  `projectedSets` specializes to the register projection and fault map.

`pathWalk` and `chunksOfMacro` reuse the original exact Codec paths.
The earlier `aligned` law remains useful for matching unfinished fuel cuts.
Arbitrary m:n certificates do not promise matching at every such cut.

The header includes three local proofs for arbitrary caller states and
layouts. `splitCodec` reuses the single return versus padding and return.
`splitVex` matches a VEX jump and return to a single Codec return.
`setReturn` sets RAX to 7 and returns in two VEX steps or three Codec
steps with intervening padding. These certificates extend the semantic
coverage without changing the automatic syntax recognizer.

## Replay

From the repository root with the pinned toolchain and Lake dependencies:

```sh
h=Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
p=Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom
lake build --wfail +$h.Thms +$h.Packets +$p.Checks
lake env leanchecker --fresh $h.Thms
lake env leanchecker $p.Packets
lake env leanchecker $h.Packets
```

The Checks module exercises every automatic action and rejects malformed
operands, temporary declarations and overflowing targets. For an axiom
audit import both headers and use `#print axioms` on the public theorems.
