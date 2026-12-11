# Calling a token source and Lemon parser from installed bags

`Model.Client` is the contract of an **external explicit-EOF client**. From
represented source and parser states with the port ready, it provides a
finite admitted sequence of concrete calls. Every finite client run has a
logical run with the same stop, ordered observation batches and represented
final source and parser states. That guarantee includes lexical errors,
resource failures, early parser stops and invalid replies. Pending pulls and
ordinary shifts use the tokenizer's decreasing rank. An accepted run can
recover the same tokens, final parser state, action world and per-push
effects in Lemon's bounded source-loop sequence. [Client definitions](../../../Silmaril/Machine/Lemon/Pipeline/Defs.lean) ·
[Lemon acceptance](../../../Silmaril/Machine/Lemon/Pipeline/Acceptance/Thms.lean)

## Install and prove the Lir entries

1. Define `Model.port`, the source and parser representations, the tokenizer,
   and the parser relation. Put ownership of the exact token representation
   and any borrowed slices in `offered`. A retained alias needs its own right
   in the parser representation. Include the entry guards in the port and
   prove they transfer at each handoff. A completed push releases the grant.
   Set the Lemon parser relation to `TokenSource.push` with the handler built
   from the independent `Actions.Contract`.
2. Supply `IR.Interface` with the numbered `next` and `push` bodies,
   installation, memory representation, watch table, argument encoding and
   decoder. Arguments can depend on the concrete state, including the
   granted token's actual address and its aliases. Prove that every admitted
   entry has a finite routed Lir return and that every such return decodes.
   Decoding retains the actual final memory and matches the entire receipt
   list in order. Prove the public observation relation from those returns
   and receipts. For a Lemon push whose hooks are the watched providers,
   use `ObservesActions` to line up the lifecycle markers and each receipt's
   effect batch with the parser report. Provider matching checks the actual function ID,
   hook, argument and result words, before and after worlds, and observations.
3. Prove the independent action contract for each matched receipt and use
   those facts in the local body postcondition. That postcondition checks
   the chosen public observations, both representations, and the grant
   transition. `IR.Interface.Valid.method` gives the installed
   `Lir.Bag.MethodContract`. `IR.Interface.Valid.client` sequences the two
   operations. The client theorem only calls those two installed functions.
   An installed driver needs its own proof that its execution implements the
   call sequence and its exit status, memory and trace.

[Lir interface](../../../Silmaril/Machine/Lemon/Pipeline/Lir/Defs.lean) ·
[Lir theorems](../../../Silmaril/Machine/Lemon/Pipeline/Lir/Thms.lean) ·
[Typed actions](../../../Silmaril/Formats/Lemon/Runtime/Actions/Defs.lean)

## Bind the SysV artifact

Supply `SysV.Installed` with both actual symbol rows and executable addresses
in one ABI-checked deployment. Its caller proof loads the linked image,
sets up the SysV arguments and return slot, and establishes the stack and
write footprint at each admitted handoff. Actual input and final memory
represent the client state. At each return the view accounts for the result
location and pairs the native watched invocations, in order, with the same
typed receipts. It checks each provider's actual PC, hook, ABI arguments and
reply, world transition and effects.

- `Installed.compiled` transfers the proved Lir methods using per-entry
  `SysVBag.Compiles` validation. Validation relates individually admitted
  calls and returns to the canonical Lir bodies and establishes concrete
  target progress. The external sequence follows from the two total calls.
- `Installed.linked` derives entry totality from per-unit body proofs
  at their actual relocated placements. The linker discharges declared
  imports with smaller-rank installed providers or named, ABI-matched,
  independently total external providers. Use `Installed.linkedClosed` for a
  fully internal structural cut. Keep the watch boundaries needed for
  the typed action receipts. Nested watched calls need a layered body proof
  supported by the native execution model.

Either route supplies `Installed.client`. `Installed.observeReturn` also
exposes the ABI and typed outcome guarantee for every admitted native first
return. [SysV theorems](../../../Silmaril/Machine/Lemon/Pipeline/SysV/Thms.lean) ·
[Link and validation guide](../compilers/lir-sysv-bag-link.md) · [Lemon compilation](sqlite-lemon-validation.md)

The Lir fixture loads a byte from linear memory after a pending pull, passes
an ordinary token and then EOF, and executes a watched provider on each push.
The two calls have different concrete arguments, and the check rejects a
receipt that substitutes the other request. The fixture uses a toy parser.
SQLite source bodies, native artifacts, and the SQLite grammar theorem each
need their own proofs. The Lemon acceptance adapter covers completed
fixed-capacity pushes with the supplied fuel and action contracts. SQLite's
synthetic semicolon policy, growable stacks, recovery and unsupported
fuel or overflow cases are outside the SQLite grammar scope here.
[Fixture](../../../Silmaril/Machine/Lemon/Pipeline/Lir/Checks.lean) ·
[Source-loop policy](lemon-token-source.md) ·
[Pinned grammar obligations](sqlite-lemon-grammar-source.md)

```sh
targets='+Silmaril.Machine.Lemon.Pipeline.Lir.Checks +Silmaril.Machine.Lemon.Pipeline.SysV.Thms +Silmaril.Machine.Lemon.Pipeline.Acceptance.Thms'
lake build --wfail $targets
lake env lean -DwarningAsError=true -DautoImplicit=false tests/formats/sqlite-lemon/PipelineAudit.lean
make check CHECK_TARGETS="$targets"
```
