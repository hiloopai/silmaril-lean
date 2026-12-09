module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Proposals

@[expose] public section

/-! # Wax full lowering, T7: the representable domain and the proposal guard

T2 names `Target.Module.proposals = []` as the guard for the Core subset (#7704). The
bridge's representable domain `inCoreModule` (`Bridge.Domain`) lies inside that guard:
`inCoreModule_proposals`.

The converse fails, for reasons that are not proposals. A payload with no proposals is
outside the shared domain when:

* a value is out of Core's range (an index `≥ 2^32`, an offset `≥ 2^64`, a lane `≥ 256`), or
  an alignment is not `2^a` with `a < 64`;
* an instruction has no opcode (`i8x16.mul`, `i32.extend32_s`, …), or a `v128` immediate
  is not 16 bytes;
* the type syntax carries a name annotation, a data segment is declarative, or the
  function and code sections differ in length;
* a body contains a `hinted` node. The writer rejects it too: hints belong to
  `Target.Metadata`.

`Bridge.Tests` checks one payload of each kind. An explicit page size, even the default
64 KiB, is also outside the domain, because only the custom-page-sizes flag `0x08` can
encode it. T2 reports it as `customPageSizes` (#7730), so it is a proposal, not a gap. So `proposals = []` is the right guard for
*which validator applies*, and `inCoreModule` is the exact guard for *the bridge*.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-- A representable instruction uses no proposal itself. -/
theorem inCore_ownProposals {i : Target.BInstr} (h : inCore i = true) :
    i.ownProposals = [] :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Proposals.own h

/-- A representable body uses no proposal. -/
theorem inCoreList_exprProposals {b : List Target.BInstr} (h : inCoreList b = true) :
    Target.exprProposals b = [] :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Proposals.expr h

/-- **The representable domain is inside the proposal guard.** -/
theorem inCoreModule_proposals {t : Target.Module} (h : inCoreModule t = true) :
    t.proposals = [] :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Proposals.module h

end Silmaril.Wasm.Wax.Full.Bridge
