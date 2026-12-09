# External calls and bounded reads in the Extended BPF VM

[CallSafety.Defs](../../../Silmaril/Machine/BPF/CallSafety/Defs.lean) exports the
checker and contract. [CallSafety.Lookup](../../../Silmaril/Machine/BPF/CallSafety/Lookup.lean)
adds a binding to the [MapBridge](MapBridge.md) oracle.
[CallSafety.Thms](../../../Silmaril/Machine/BPF/CallSafety/Thms.lean) exports both
interfaces and their proofs under `Silmaril.Machine.BPF.CallSafety`.

## Guarantees

| Entry point | What acceptance proves |
| --- | --- |
| `check policy fuel p` | `check_sound` proves that every reachable call resolves and its required arguments satisfy the signature. `Run_failure` identifies the only possible fault and its permitted request and reply. `Run_noUB` and `run_noUB` exclude every VM UB. |
| `Verifier.checkCert (entry policy) (transfer policy p) cert` | `certificate_sound` gives the same reachable-state guarantee for any closed certificate. |
| `checkBytes policy order profile features fuel bs` | `checkBytes_iff` recovers the accepted program. `RunBytes_noUB` excludes UB when the VM uses that same order, profile and features. |
| `check (lookupPolicy m) fuel p` with `lookupReady m cpu` | `lookup_noFault` and its bytecode counterpart `lookupBytes_noFault` exclude **all** faults with `MapBridge.driver cpu` and the key input described below. |

The general results quantify over any [Extended](Extended.md) configuration,
shared state type, entry world and context satisfying the input kind, any
environment satisfying `Contract`, and every execution budget. Relational
runs cover all allowed effects. The executable driver must follow the
environment on the path taken. The [ISA](ISA.md) decoder checks the whole
byte stream. The decoded checker checks reachable instructions only.

## Contract and abstract state

* `Policy.resolve` distinguishes helper and kfunc targets. A signature lists
  required argument kinds by zero-based index into R1–R5. Each listed register
  must be initialized. `.word` accepts any word, including an address. Other
  requirements use exact tag equality. Unlisted registers may be unreadable.
  Permission here is relative to this supplied table. Hook, license and BTF
  authorization belong to the host.
* `Region m v n` requires a nonzero eight-byte-aligned base, a nonwrapping
  span outside the VM's reserved stack slots and a readable byte at each
  offset below `n`. Values are arbitrary. The proof accounts for the stack
  overlay installed by `Extended.initial`. `region_load` derives successful
  VM reads from byte facts, for either endianness and either alignment setting.
* On a permitted request, a returning reply must satisfy the result kind
  in the **new** memory and preserve frame zero byte for byte. Other memory,
  packet and shared metadata may change. A terminating reply may supply any
  value and world. A failure must be `.rejected .external`. These are local
  conditions on requests and replies, independent of the program or checker.
* An environment may supply no replies, in which case the call has no
  successor. Permission still holds. An explicit rejection stops the VM.
  A null return continues execution. Neither general progress nor termination
  follows from acceptance.

The checker tracks exact literals, readable regions and nullable regions.
MOV64 copies the tag. JEQ64/JNE64 against immediate zero split a nullable
register into exact zero and a readable region. Both paths must check.
Ordinary and signed non-stack loads require a region, a nonnegative constant
offset, natural alignment and room for the entire access. Only the tested
register is refined. Returning calls clear R1–R5 and all prior value tags,
including saved pointers in R6–R9. Saved words and initialized stack bytes
remain usable.

The [local simulation](../../../Silmaril/Proofs/Machine/BPF/CallSafety/Sound.lean)
uses `Safety.models` for the [base analyzer](Safety.md). Unaffected tags
survive scalar instructions, branches and stack accesses. Packet instructions
drop all tags. The [Verifier](Verifier.md) checks closure of the worklist
result. Its search budget does not limit VM steps. Cycles can pass.
Reachable local calls, atomics, relocations and non-stack stores are outside
the profile. Pointer arithmetic and spills lose the region tag. There is no
alias tracking, information-flow guarantee, or restriction on returning an
address as a word. Linux verifier acceptance and kernel or JIT correctness
are outside the claim.

## Bound map lookup

`lookupPolicy m` binds only helper 1. R1 must hold the exact synthetic
`MapBridge.handle` and R2 must point to a key-sized region. The initial R1
points to supplied key bytes. This is a model input convention, with no
particular Linux hook layout. `lookupReady` checks the CPU, hash/array
family (including per-CPU variants) and the width of every stored value.
It does not certify creation metadata or lane counts.

`lookup_returns` proves that every permitted request in this map state
decodes and returns null or a readable value-sized region, preserving the
map and frame. The proof handles stored lanes and implicit array defaults.
`lookup_contract` and `lookup_follows` discharge the environment and driver
obligations. They use the actual oracle without a runtime reply filter.
Execution starts at `Extended.initial world ctx` with `world.shared = m`.
The map stays fixed. Map mutation and reuse of a borrow across calls are
outside this binding.

`lookupWord_accepts` covers every map with four-byte keys and values.
The program copies R1 to R2, loads the prebound handle as a wide literal,
calls helper 1 and skips the load on null. The
[vectors](../../../Silmaril/Machine/BPF/CallSafety/Tests.lean) supply the
key bytes and prove that the encoded program exits with 125 on a hit and
zero on a miss. They also cover a synthetic module-qualified kfunc,
explicit rejection, scratch registers, stale borrows, incorrect guards,
span and alignment errors, stack initialization, cycles and both wire orders.

## Public references and checks

* [RFC 9669 §4.3](https://www.rfc-editor.org/rfc/rfc9669.html#section-4.3)
  and [§5](https://www.rfc-editor.org/rfc/rfc9669.html#section-5) specify
  jumps, calls and loads. The [RFC text](https://www.rfc-editor.org/rfc/rfc9669.txt)
  has SHA-256 `54f2d19798d73937befd63ebf7fa65f1a2f1d4a5be29404fb641ca73bb8a1469`.
* Linux v6.18 [helper ID][id], [UAPI contract][uapi],
  [lookup prototype][proto], [register ABI][abi] and [null refinement][null].
  Fixed addresses, region alignment and borrow invalidation follow the
  Lean profile. Linux also tracks related copies of a nullable pointer.

[id]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L5872
[uapi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L1912-L1917
[proto]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/helpers.c#L50-L56
[abi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/standardization/abi.rst#L19-L27
[null]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/verifier.rst#L189-L196

With the repository toolchain and dependencies, run

```sh
lake --wfail build +Silmaril.Machine.BPF.CallSafety.Thms +Silmaril.Machine.BPF.CallSafety.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.CallSafety.Tests
```
