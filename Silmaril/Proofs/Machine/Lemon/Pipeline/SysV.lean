module

public import Silmaril.Machine.Lemon.Pipeline.SysV.Defs
import Silmaril.Machine.Lemon.Pipeline.Lir.Thms
import Silmaril.Machine.Link.SysVBag.Thms
import Silmaril.Machine.Link.Total.Thms
import Silmaril.Machine.Link.Unit.Thms
import Silmaril.Machine.Link.Contract.Thms

namespace Silmaril.Machine.Lemon.Pipeline.SysV.Proofs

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

public theorem canonical [DecidableEq Reg] (valid : ir.Valid model actions) (method : Export)
    (symbol : NameBytes) : (native.canonical ir model actions method symbol).Contract := by
  refine ⟨valid.installed, fun req => valid.imports req.1 (native.state req.2), ?_⟩
  rintro ⟨q, before⟩ mem ⟨operation, admitted, rfl⟩
  subst method
  exact valid.method admitted

public theorem linked {rank : Nat → Nat} {external : List (Entry Abi.Conv (SysVBag.Spec (CallRequest T N) Hook))}
    (bodies : link.Local (SysVBag.logic (CallRequest T N) Hook) link.image)
    (imports : link.Imports (SysVBag.logic (CallRequest T N) Hook) rank external)
    (externals : link.Externals (SysVBag.logic (CallRequest T N) Hook) link.image external) :
    installed.Total := by
  intro method
  let e := installed.entry method
  have exports := link.compose Unit.x86_sectionLocal (Contract.Extends.refl _) bodies imports externals
  have address : link.address e.row.name = some e.address := by
    rw [e.name]
    exact e.symbolAt
  have total := exports e.slot e.unit e.installed e.row e.exported e.address address
  change SysVBag.Spec.Total e.address e.row.spec link.image at total
  simpa only [e.describes] using total

public theorem observeReturn (total : installed.Total) {q before ret}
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
        List.Forall₂ native.provider.Matches ret.1 out.receipts := by
  rcases ret with ⟨calls, final⟩
  obtain ⟨abi, represents, post⟩ := ((total (exportOf q)) (q, before) _ admitted).2 calls final run
  obtain ⟨out, decoded, imports, semantic⟩ := post
  exact ⟨abi, out, decoded, imports, semantic, represents out decoded⟩

public theorem sound (total : installed.Total) :
    installed.runner.Satisfies (model.comap native.state).contract ∧
      installed.runner.RespectsImports (model.comap native.state).admits actions := by
  have returns : ∀ {q before reply after events receipts},
      installed.runner q before reply after events receipts →
      (∀ receipt ∈ receipts, Operations.Receipt.Valid actions receipt) ∧
        (model.comap native.state).post q before reply after events := by
    rintro q before reply after events receipts ⟨ret, admitted, run, _, _, _, _, decoded, _⟩
    obtain ⟨_, out, observed, imports, post, _⟩ := observeReturn total admitted run
    have eq := Option.some.inj (observed.1.symm.trans decoded.1)
    cases eq
    exact ⟨imports, (Model.post_comap (model := model) native.state q before reply after events).mpr post⟩
  refine ⟨⟨fun _ run => (returns run).2, ?_⟩, fun _ run => (returns run).1⟩
  intro q before admitted
  have entry := installed.admits q before ((Model.admits_comap (model := model) native.state q before).mp admitted)
  obtain ⟨calls, final, run⟩ := ((total (exportOf q)) (q, before) _ entry).1
  obtain ⟨_, out, decoded, _, _, after, finish, memory, represented, finalRep, result, matched⟩ :=
    observeReturn total entry (ret := (calls, final)) run
  refine ⟨out.reply, after, out.events, out.receipts, (calls, final), entry, run, finish, memory, ?_, result, ?_, matched⟩
  · exact represented.symm ▸ finalRep
  · rw [represented]
    cases out
    exact decoded

end Silmaril.Machine.Lemon.Pipeline.SysV.Proofs
