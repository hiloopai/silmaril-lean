module

public import Silmaril.Machine.Lemon.Pipeline.SysV.Defs
public import Silmaril.Machine.Lemon.Pipeline.Lir.Thms
import Silmaril.Proofs.Machine.Lemon.Pipeline.SysV
import Silmaril.Machine.Link.SysVBag.Thms

namespace Silmaril.Machine.Lemon.Pipeline.SysV

open Silmaril.Tokens.Driver
open Silmaril.Semantics.FunctionBag
open Silmaril.Semantics.TrackA.Interaction (Signature)
open Silmaril.Formats.ELF (NameBytes)
open Silmaril.Machine.Link
open Silmaril.Machine.Link.Unit (TU Entry)
open Silmaril.Machine.Lemon.Native (returned resultAt)

variable {α L T E F R C P SO PO Reg IRHook Hook N World : Type}
variable {Actions : Signature.{0, 0}} {Observe : Actions.Request → Type}
variable {native : Interface T C N IRHook Hook World Actions Observe}
variable {ir : IR.Interface T E F R C SO PO Reg IRHook World Actions Observe}
variable {model : Model α L T E F R C P SO PO}
variable {actions : Operations.Contract Actions World Observe}
variable {units : List (TU Abi.Conv (SysVBag.Spec (CallRequest T N) Hook))}
variable {tags : List (NameBytes × Abi.Conv)}
variable {link : SysVBag.Deployment (CallRequest T N) Hook units tags}
variable {symbols : Export → NameBytes}
variable {installed : Installed native ir model actions link symbols}

/-- Use the two installed IR methods as the source of per-entry validation. -/
public theorem Installed.compiled [DecidableEq Reg] (valid : ir.Valid model actions)
    (validation : ∀ method, SysVBag.Compiles (native.canonical ir model actions method (symbols method))
      (native.view ir model method) (installed.entry method).address link.image) : installed.Total :=
  fun method => (validation method).sound (Proofs.canonical valid method (symbols method))

/-- Compose the local body proofs at their actual relocated placements.
Any residual external assumption is named, resolved, ABI-matched and total. -/
public theorem Installed.linked {rank : Nat → Nat}
    {external : List (Entry Abi.Conv (SysVBag.Spec (CallRequest T N) Hook))}
    (bodies : link.Local (SysVBag.logic (CallRequest T N) Hook) link.image)
    (imports : link.Imports (SysVBag.logic (CallRequest T N) Hook) rank external)
    (externals : link.Externals (SysVBag.logic (CallRequest T N) Hook) link.image external) : installed.Total :=
  Proofs.linked bodies imports externals

/-- A fully internalized cut discharges the provider assumptions at
the link's resolved addresses. -/
public theorem Installed.linkedClosed {Effect Place : Type}
    {shape : Shape Abi.Conv Effect} {policy : LinkPolicy Abi.Conv Effect Place}
    {cut : LinkWitness shape policy} {rank : Nat → Nat}
    (bodies : link.Local (SysVBag.logic (CallRequest T N) Hook) link.image)
    (bound : SysVBag.Internalizes link cut rank) : installed.Total :=
  installed.linked bodies bound.imports (fun _ member => nomatch member)

/-- Every actual first return of an admitted call exposes its ABI result,
matched provider receipts, and the next client state. -/
public theorem Installed.observeReturn (total : installed.Total) {q before ret}
    (admitted : (native.spec ir model actions (exportOf q)).Admitted
      (installed.entry (exportOf q)).address link.image (q, before) (native.setup q before))
    (run : (native.setup q before).runs link.image ret) :
    returned (native.setup q before).state (native.setup q before).exit ret.2 ∧
    ∃ out, ir.Decodes q (native.state before) (native.observe q before ret) out ∧
      (∀ receipt ∈ out.receipts, receipt.Valid actions) ∧
      model.post q (native.state before) out.reply out.after out.events ∧
      ∃ after, native.finish q before ret = some after ∧ native.memory after = ret.2.m.memory ∧
        native.state after = out.after ∧ native.represents ret.2.m.memory out.after ∧
        resultAt ret.2 (native.result q (native.observe q before ret).values) ∧
        List.Forall₂ native.provider.Matches ret.1 out.receipts :=
  Proofs.observeReturn total admitted run

/-- Native calls satisfy the same protocol at their concrete handoff and
respect the action contracts on the observed, matched provider receipts. -/
public theorem Installed.sound (total : installed.Total) :
    installed.runner.Satisfies (model.comap native.state).contract ∧
      installed.runner.RespectsImports (model.comap native.state).admits actions :=
  Proofs.sound total

/-- Sequence the two native entries through the explicit-EOF policy. This
statement describes an external client of those entries. -/
public theorem Installed.client (total : installed.Total) :
    (model.comap native.state).Client installed.runner :=
  (model.comap native.state).client (installed.sound total).1

end Silmaril.Machine.Lemon.Pipeline.SysV
