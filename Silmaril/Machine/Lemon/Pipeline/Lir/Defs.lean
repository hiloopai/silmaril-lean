module

public import Silmaril.Machine.Lemon.Pipeline.Defs
public import Silmaril.Machine.CBackend.Lir.Bag.Defs
public import Silmaril.Formats.Lemon.Runtime.Actions.Defs
public import Mathlib.Data.List.Forall2

/-! The concrete Lir entry and import boundaries for the token-to-Lemon pipeline. -/

@[expose] public section
namespace Silmaril.Machine.Lemon.Pipeline

open Silmaril.Tokens.Driver
open Silmaril.Semantics.FunctionBag
open Silmaril.Semantics.TrackA.Interaction (Signature)

inductive Export where
  | next
  | push
  deriving DecidableEq

def exportOf {T : Type} : Request T → Export
  | .next => .next
  | .push _ => .push

structure Outcome (T E F R C SO PO Receipt : Type) (q : Request T) where
  reply : (signature T E F R).Response q
  after : C
  events : List (observation (T := T) SO PO q)
  receipts : List Receipt

namespace IR

structure Return (Hook : Type) where
  calls : List (Lir.Receipt Hook)
  values : List Lir.Word
  memory : Lir.Memory

/-- Interpret a provider boundary in the same memory and word model as the
actual Lir call. Both sides of the world representation are checked. -/
structure Provider (Actions : Signature.{0, 0}) (Hook World : Type)
    (Observe : Actions.Request → Type) where
  target : Actions.Request → Lir.FuncId
  hook : Actions.Request → Hook
  args : Actions.Request → List Lir.Word
  reply : (q : Actions.Request) → Actions.Response q → List Lir.Word → Prop
  world : Lir.Memory → World → Prop
  observes : (q : Actions.Request) → Lir.Receipt Hook → List (Observe q) → Prop

def Provider.Matches {Actions : Signature.{0, 0}} {Hook World : Type}
    {Observe : Actions.Request → Type} (provider : Provider Actions Hook World Observe)
    (raw : Lir.Receipt Hook) (receipt : Operations.Receipt Actions World Observe) : Prop :=
  raw.target = provider.target receipt.request ∧ raw.hook = provider.hook receipt.request ∧
    raw.args = provider.args receipt.request ∧ provider.reply receipt.request receipt.reply raw.values ∧
    provider.world raw.before receipt.before ∧ provider.world raw.after receipt.after ∧
    provider.observes receipt.request raw receipt.events

abbrev LemonProvider (C A K S R T V Hook W O : Type) :=
  Provider (Formats.Lemon.Runtime.Actions.signature C A K S R T V) Hook W (fun _ => O)

variable {T E F R C SO PO Reg Hook World : Type}
variable {Actions : Signature.{0, 0}} {Observe : Actions.Request → Type}

/-- The client state may carry ownership and alias information alongside memory.
Argument encoding can use that state, including the exact outstanding grant. -/
structure Interface (T E F R C SO PO Reg Hook World : Type)
    (Actions : Signature.{0, 0}) (Observe : Actions.Request → Type) where
  bag : Lir.Bag Export Reg
  link : Lir.Installation Reg
  memory : C → Lir.Memory
  args : Request T → C → List Lir.Word
  watch : Request T → C → Lir.FuncId → Option Hook
  provider : Provider Actions Hook World Observe
  decode : (q : Request T) → C → Return Hook →
    Option (Outcome T E F R C SO PO (Operations.Receipt Actions World Observe) q)
  observes : (q : Request T) → C → Return Hook →
    List (Operations.Receipt Actions World Observe) → List (observation SO PO q) → Prop

variable (api : Interface T E F R C SO PO Reg Hook World Actions Observe)

def Interface.Decodes (q : Request T) (before : C) (raw : Return Hook)
    (out : Outcome T E F R C SO PO (Operations.Receipt Actions World Observe) q) : Prop :=
  api.decode q before raw = some out ∧ api.memory out.after = raw.memory ∧
    List.Forall₂ api.provider.Matches raw.calls out.receipts ∧
    api.observes q before raw out.receipts out.events

def Interface.Returns [DecidableEq Reg] (q : Request T) (before : C) (raw : Return Hook) : Prop :=
  ∃ f start, api.bag.entry (exportOf q) = some f ∧
    api.link.program.start f (api.args q before) (api.memory before) = some start ∧
    api.bag.Run api.link (api.watch q before) start raw.calls raw.values raw.memory

/-- Only returns of actual installed function bodies can feed the client. -/
def Interface.runner [DecidableEq Reg] :
    BagRunner C T E F R SO PO (Operations.Receipt Actions World Observe) :=
  fun q before reply after events receipts =>
    ∃ raw, api.Returns q before raw ∧ api.Decodes q before raw ⟨reply, after, events, receipts⟩

variable {α L P : Type} (model : Model α L T E F R C P SO PO)
variable (actions : Operations.Contract Actions World Observe)

/-- The per-entry guarantee used by both the Lir proof and translation. -/
def Interface.Post (q : Request T) (before : C) (raw : Return Hook) : Prop :=
  ∃ out, api.Decodes q before raw out ∧ (∀ receipt ∈ out.receipts, receipt.Valid actions) ∧
    model.post q before out.reply out.after out.events

/-- Local proof obligations for two installed exports. The body proof may use
the action contracts only on matched receipts from the actual execution. -/
structure Interface.Valid [DecidableEq Reg] : Prop where
  installed : api.bag.Installed api.link
  imports : ∀ q before, api.bag.Imports api.link (api.watch q before)
  progress : ∀ q before, model.admits q before → ∃ raw, api.Returns q before raw
  decode : ∀ q before raw, model.admits q before → api.Returns q before raw →
    ∃ out, api.Decodes q before raw out
  providers : ∀ q before raw, model.admits q before → api.Returns q before raw →
    ∀ concrete ∈ raw.calls, ∀ receipt, api.provider.Matches concrete receipt → receipt.Valid actions
  body : ∀ q before raw out, model.admits q before → api.Returns q before raw →
    api.Decodes q before raw out → (∀ receipt ∈ out.receipts, receipt.Valid actions) →
    model.post q before out.reply out.after out.events

end IR
end Silmaril.Machine.Lemon.Pipeline
