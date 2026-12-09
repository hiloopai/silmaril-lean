# BPF verifier contracts

The [definitions](../../../Silmaril/Machine/BPF/Verifier/Defs.lean) include two executable
checks on a decoded eBPF fragment. The [theorems](../../../Silmaril/Machine/BPF/Verifier/Thms.lean)
prove the following for **every** input word in the profile below.

| Accepted by | Guarantee |
| --- | --- |
| `Fragment.check fuel p` | Every reachable instruction fetch and evaluation continues or halts without a modeled fault. |
| `Fragment.checkRanked fuel rank p` | The same safety property and termination, using strict rank decrease. |

An unconditional jump to itself passes the first check with fuel 1. The
[vectors](../../../Silmaril/Machine/BPF/Verifier/Tests.lean) prove that it does not terminate.
They also check a ranked branch, concrete results, stack aliasing and overwrite, both stack
limits, initialization, invalid fetches and incomplete certificates.

## Acceptance and composition

In `Silmaril.Machine.BPF.Verifier`, `Checker P` is the total Boolean interface on any
program type. `accepts`, `Sound`, and `Complete` use the conventions of
[Silmaril.Accept](../../../Silmaril/Semantics/Accept/Defs.lean). The reference predicate
can be `accepts referenceChecker` or any fixed specification. Soundness means inclusion
in the reference set. Completeness reverses that inclusion. Neither implies agreement
with a particular Linux verifier unless that verifier is the reference.

Open `Lean.Order` and `open scoped Std.Internal.Order` for the existing pointwise
complete lattice on `Pred P`. `included_iff`, `union_eq_sup`, and `intersection_eq_inf`
identify its order and arbitrary bounds. The empty union rejects everything and the
empty intersection accepts everything. Arbitrary bounds need not be computable.
`Below run` pulls inclusion back to implementation labels. Mutual inclusion identifies
their acceptance sets, without identifying labels, traces, costs or diagnostics.

For finite lists, `consensus` requires every checker to accept and `alternatives`
requires at least one. One sound member suffices for sound consensus. All members must
be sound for sound alternatives. Completeness obeys the dual rules. `translated`
rejects failed translations. Its soundness theorem requires a proof that target validity
implies source validity for every successful translation.

## Certificate interface for other machines

1. Supply a `System S` with initial states, a possibly nondeterministic step relation
   and a local `good` predicate. Include all fault conditions in that predicate.
2. Choose an abstract state type `A` with decidable equality, an entry state, a
   `Transfer A` and a relation `covers : A → S → Prop`.
3. Prove `Models`. Entry must cover every initial state. Whenever transfer succeeds,
   each covered state must be good and **every** concrete step must have a covering
   abstract successor. `none` fails the check. `some []` requires no concrete steps.
4. Apply `checkCert_sound` to a supplied list, or `verify_sound` to the result of
   bounded worklist exploration. Use `ranked_sound` with a natural-number rank to
   obtain accessibility for the forward step relation from every initial state.
   Accessibility alone allows stuck states.

The trusted check requires entry membership, successful transfer for every listed
state and membership of every successor. Induction on finite reachability establishes
coverage, including at depth zero. For the ranked check, strong induction on rank
establishes accessibility. The [proofs](../../../Silmaril/Proofs/Machine/BPF/Verifier/Safety.lean)
use no correctness assumption about the worklist or certificate producer.

Fuel counts worklist removals, including duplicates. A partial search can succeed only
if its candidate already passes all closure checks. Fuel places no bound on execution
length. List membership uses exact equality, so distinct states at one PC can coexist.
There is no widening or claim of completeness or scalability.

## Decoded profile

The [fragment proof](../../../Silmaril/Proofs/Machine/BPF/Verifier/Fragment.lean) establishes
`Fragment.models` for separate concrete and abstract instruction functions. The
abstraction retains register kinds, exact frame offsets and a list of initialized stack
slots. It forgets scalar values and checks both conditional edges, even for constants.
Different paths can have different initialized slots at the same PC.

* Entry is slot 0. R1 points to a synthetic read-only context containing one arbitrary
  64-bit word at offset 0. R10 is the immutable frame pointer. Other registers and
  all stack slots start unreadable. R0 must contain a scalar at exit.
* Each instruction occupies one slot. `movImm` and `addImm` use signed 32-bit
  immediates with 64-bit scalar operations modulo 2⁶⁴. `mov` copies an initialized
  value, including its pointer kind. Frame addition uses integer offsets in [−512, 0].
* `store` and `load` use signed 16-bit byte displacements. Stack accesses require a
  frame pointer and an aligned eight-byte slot wholly inside [−512, 0). Stores write
  scalars. Loads require a prior write or the single permitted context read.
* `ja` and scalar `jeqImm` use signed 16-bit displacements from the following slot.
  Equality compares against the sign-extended immediate. A negative or missing PC
  faults, including fallthrough past the end. `exit` returns the word in R0.

This profile covers selected ALU64, JMP and regular doubleword memory forms. It
implements no complete RFC conformance group. A decoder must validate opcodes,
reserved fields and register bounds before constructing instructions, including
checking bounds before converting numbers to `Fin`. The model has no byte decoder,
wide instructions, scalar range refinement, variable pointer offsets, pointer spills,
partial-width memory, real context ABI, calls, maps or packet access. It checks
reachable control flow and imposes no global dead-code policy. No correspondence
with a separate VM, Linux acceptance, kernel execution or JIT is assumed or proved.

## Sources

* [RFC 9669 §§3–5](https://www.rfc-editor.org/rfc/rfc9669.html#section-3) defines the
  instruction fields and operations. The [RFC text](https://www.rfc-editor.org/rfc/rfc9669.txt)
  has SHA-256 `54f2d19798d73937befd63ebf7fa65f1a2f1d4a5be29404fb641ca73bb8a1469`.
* Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
  [UAPI bpf.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h)
  and [bpf_common.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf_common.h)
  give register numbers, field widths and instruction classes.
  [filter.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/filter.h)
  gives the frame register and stack limit.
  [Verifier documentation](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/verifier.rst)
  motivates initialization and pointer-kind checks.
* [eBPF Docs verifier overview](https://docs.ebpf.io/linux/concepts/verifier/)
  ([pinned source](https://github.com/isovalent/ebpf-docs/blob/c4bf3711a483c0cf147fc1b84907a4c464f60c31/docs/linux/concepts/verifier.md))
  describes path analysis and Linux loop handling. The optional rank check here
  is a sufficient condition specific to this model.

## Checking

Use the repository's pinned toolchain. The topic imports only Lean's bundled libraries.

```sh
lake --wfail build +Silmaril.Machine.BPF.Verifier.Thms +Silmaril.Machine.BPF.Verifier.Tests
```

For a standalone build without fetching the other Lake dependencies, run from the
repository root with the pinned `lean` on the path.

```sh
set -eu
export LEAN_PATH="$(mktemp -d)"
d=Silmaril/Machine/BPF/Verifier
t=Silmaril/Proofs/Machine/BPF/Verifier
mkdir -p "$LEAN_PATH/$d" "$LEAN_PATH/$t"
for m in "$d/Defs" "$t/Safety" "$t/Fragment" "$d/Thms" "$d/Tests"; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
done
leanchecker --fresh Silmaril.Machine.BPF.Verifier.Tests
```
