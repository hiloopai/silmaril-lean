module

public import Silmaril.Machine.Lemon.Pipeline.Lir.Defs
public import Silmaril.Machine.Link.SysVBag.Defs

/-! The same external client operating the placed SysV entry points. -/

@[expose] public section
namespace Silmaril.Machine.Lemon.Pipeline.SysV

open Silmaril.Tokens.Driver
open Silmaril.Semantics.FunctionBag
open Silmaril.Semantics.TrackA.Interaction (Signature)
open Silmaril.Formats.ELF (NameBytes)
open Silmaril.Machine.Link
open Silmaril.Machine.Lemon.Native (Arg Invocation pc resultAt)
open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)

variable {α L T E F R C P SO PO Reg IRHook Hook N World : Type}
variable {Actions : Signature.{0, 0}} {Observe : Actions.Request → Type}

abbrev CallRequest (T N : Type) := Request T × N

/-- The concrete target, SysV argument and result locations, and represented
world on both sides of a watched provider call. -/
structure Provider (Actions : Signature.{0, 0}) (Hook World : Type)
    (Observe : Actions.Request → Type) where
  target : Actions.Request → Word
  hook : Actions.Request → Hook
  args : Actions.Request → List Arg
  result : (q : Actions.Request) → Actions.Response q → Option Arg
  world : XState → World → Prop
  observes : (q : Actions.Request) → Invocation Hook → List (Observe q) → Prop

def Provider.Matches (provider : Provider Actions Hook World Observe)
    (raw : Invocation Hook) (receipt : Operations.Receipt Actions World Observe) : Prop :=
  pc raw.entry = provider.target receipt.request ∧ raw.hook = provider.hook receipt.request ∧
    raw.agrees (provider.args receipt.request) (provider.result receipt.request receipt.reply) ∧
    provider.world raw.entry receipt.before ∧ provider.world raw.final receipt.after ∧
    provider.observes receipt.request raw receipt.events

structure Interface (T C N IRHook Hook World : Type)
    (Actions : Signature.{0, 0}) (Observe : Actions.Request → Type) where
  state : N → C
  memory : N → Silmaril.Process.Memory
  represents : Silmaril.Process.Memory → C → Prop
  setup : Request T → N → SysVBag.Call Hook
  finish : Request T → N → SysVBag.Return Hook → Option N
  observe : Request T → N → SysVBag.Return Hook → IR.Return IRHook
  result : Request T → List Lir.Word → Option Arg
  provider : Provider Actions Hook World Observe

variable (native : Interface T C N IRHook Hook World Actions Observe)
variable (ir : IR.Interface T E F R C SO PO Reg IRHook World Actions Observe)
variable (model : Model α L T E F R C P SO PO)
variable (actions : Operations.Contract Actions World Observe)

/-- Forget the call setup while keeping the exact abstract precondition and
the same concrete Lir word arguments and provider trace. -/
def Interface.canonical (method : Export) (symbol : NameBytes) :
    SysVBag.Canonical (CallRequest T N) Export Reg IRHook (IR.Return IRHook) where
  bag := ir.bag
  installation := ir.link
  method := method
  symbol := symbol
  watch req := ir.watch req.1 (native.state req.2)
  args req := ir.args req.1 (native.state req.2)
  pre req mem := exportOf req.1 = method ∧ model.admits req.1 (native.state req.2) ∧
    mem = ir.memory (native.state req.2)
  observe _ _ calls values mem := ⟨calls, values, mem⟩
  guarantee req raw := ir.Post model actions req.1 (native.state req.2) raw

def Interface.view (method : Export) :
    SysVBag.View (CallRequest T N) Hook (IR.Return IRHook) where
  pre req c := exportOf req.1 = method ∧ model.admits req.1 (native.state req.2) ∧
    c = native.setup req.1 req.2 ∧ c.state.m.memory = native.memory req.2 ∧
    native.represents c.state.m.memory (native.state req.2) ∧
    List.Forall₂ Arg.matchesWord c.args (ir.args req.1 (native.state req.2))
  observe req _ ret := native.observe req.1 req.2 ret
  represents req _ ret := ∀ out, ir.Decodes req.1 (native.state req.2)
      (native.observe req.1 req.2 ret) out →
    ∃ final, native.finish req.1 req.2 ret = some final ∧
      native.memory final = ret.2.m.memory ∧ native.state final = out.after ∧
      native.represents ret.2.m.memory out.after ∧
      resultAt ret.2 (native.result req.1 (native.observe req.1 req.2 ret).values) ∧
      List.Forall₂ native.provider.Matches ret.1 out.receipts

def Interface.spec (method : Export) : SysVBag.Spec (CallRequest T N) Hook :=
  (native.view ir model method).spec fun req raw => ir.Post model actions req.1 (native.state req.2) raw

open Silmaril.Machine.Link.Unit (TU)

variable {units : List (TU Abi.Conv (SysVBag.Spec (CallRequest T N) Hook))}
variable {tags : List (NameBytes × Abi.Conv)}

/-- Two exported entries at their actual addresses in the same relocated
artifact. The external caller sets up arguments and a return slot for each call. -/
structure Installed (link : SysVBag.Deployment (CallRequest T N) Hook units tags)
    (symbols : Export → NameBytes) where
  entry : ∀ method, SysVBag.ExportAt link (symbols method) (native.spec ir model actions method)
  admits : ∀ q before, model.admits q (native.state before) →
    (native.spec ir model actions (exportOf q)).Admitted (entry (exportOf q)).address link.image
      (q, before) (native.setup q before)

variable {native ir model actions}
variable {link : SysVBag.Deployment (CallRequest T N) Hook units tags}
variable {symbols : Export → NameBytes}
variable (installed : Installed native ir model actions link symbols)

/-- Per-entry totality in the deployed image. Each route derives this from
body-level evidence, before invoking the client theorem. -/
def Installed.Total : Prop :=
  ∀ method, SysVBag.Spec.Total (installed.entry method).address
    (native.spec ir model actions method) link.image

/-- A call in the native runner is a first return of the actual machine with
the entry's ABI admission, its checked result and its ordered provider calls. -/
def Installed.runner :
    BagRunner N T E F R SO PO (Operations.Receipt Actions World Observe) :=
  fun q before reply after events receipts =>
    let c := native.setup q before
    ∃ ret, (native.spec ir model actions (exportOf q)).Admitted
        (installed.entry (exportOf q)).address link.image (q, before) c ∧
      c.runs link.image ret ∧ native.finish q before ret = some after ∧
      native.memory after = ret.2.m.memory ∧ native.represents ret.2.m.memory (native.state after) ∧
      resultAt ret.2 (native.result q (native.observe q before ret).values) ∧
      ir.Decodes q (native.state before) (native.observe q before ret)
        ⟨reply, native.state after, events, receipts⟩ ∧
      List.Forall₂ native.provider.Matches ret.1 receipts

end Silmaril.Machine.Lemon.Pipeline.SysV
