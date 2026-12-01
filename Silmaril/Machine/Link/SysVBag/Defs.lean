module

public import Silmaril.Machine.Abi.SystemV.Execution.Defs
public import Silmaril.Machine.CBackend.Lir.Bag.Translation.Defs
public import Silmaril.Machine.Link.Total.Defs

/-! Compiling canonical Lir methods to co-installed x86-64 SysV entries. -/

@[expose] public section
namespace Silmaril.Machine.Link.SysVBag

open Silmaril.Formats.ELF (NameBytes)
open Silmaril.Machine.Lemon.Native
open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Silmaril.X86.Linking.Relocation (accepts relocate)
open Contract (Image)
open Silmaril.Machine.Link.Unit (TU)

structure Call (Hook : Type) where
  state : XState
  exit : Word
  args : List Arg
  stackLow : Nat
  writes : Nat → Prop
  watch : Word → Option (Hook × Transfer)

def Call.bounds {Hook : Type} (c : Call Hook) (image : Image) : Bounds :=
  ⟨image, c.stackLow, sp c.state, c.writes⟩

abbrev Return (Hook : Type) := List (Invocation Hook) × XState

def Call.runs {Hook : Type} (c : Call Hook) (code : Image) (r : Return Hook) : Prop :=
  Run c.watch (c.bounds code) c.exit c.state r.1 r.2

structure Spec (Request Hook : Type) where
  pre : Request → Call Hook → Prop
  post : Request → Call Hook → Return Hook → Prop

structure Spec.Admitted {Request Hook : Type} (spec : Spec Request Hook) (address : Nat)
    (image : Image) (req : Request) (c : Call Hook) : Prop where
  entry : (pc c.state).toNat = address
  code : executable image address
  loaded : Loaded image c.state.m.memory
  userMemory : UserMemory c.state.m.memory
  separated : ∀ a, (c.bounds image).scratch a ∨ c.writes a →
    c.state.m.memory.permits .write a = true
  watchEntry : c.watch (pc c.state) = none
  watchExit : c.watch c.exit = none
  abi : callAt c.state c.exit c.args
  pre : spec.pre req c

/-- Each admitted call has a finite concrete return. All such returns obey
the SysV return convention and the semantic postcondition. The run bounds
enforce the write policy on every step, including provider execution. -/
def Spec.Total {Request Hook : Type} (address : Nat) (spec : Spec Request Hook)
    (image : Image) : Prop :=
  ∀ req c, spec.Admitted address image req c →
    Silmaril.Machine.Lemon.Native.Total (c.bounds image) c.watch c.exit c.state (fun calls final => spec.post req c (calls, final))

def Spec.Sub {Request Hook : Type} (offered required : Spec Request Hook) : Prop :=
  ∀ req c, required.pre req c → offered.pre req c ∧
    ∀ r, offered.post req c r → required.post req c r

def logic (Request Hook : Type) : Total.Logic (Spec Request Hook) where
  Returns := Spec.Total
  Sub := Spec.Sub
  sub := fun sub returns req c admitted =>
    let compatible := sub req c admitted.pre
    let result := returns req c { admitted with pre := compatible.1 }
    ⟨result.1, fun calls final run =>
      let post := result.2 calls final run
      ⟨post.1, compatible.2 _ post.2⟩⟩

/-- This profile admits SysV function imports, with no convention adapters.
An absolute import needs a separately named and tagged provider. -/
def abiPolicy (absoluteTags : List (NameBytes × Abi.Conv)) : Abi.Policy Abi.Conv :=
  { compatible := fun a b => decide (a = .sysv64 ∧ b = .sysv64), externals := absoluteTags }

abbrev Deployment (Request Hook : Type) (units : List (TU Abi.Conv (Spec Request Hook)))
    (absoluteTags : List (NameBytes × Abi.Conv) := []) :=
  Total.Linked accepts relocate (abiPolicy absoluteTags) units

def symbolBytes (name : String) : NameBytes :=
  name.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat

open Silmaril.Semantics.FunctionBag (Shape LinkPolicy LinkWitness)

/-- Bind a closed structural cut to concrete ELF imports. The caller owner
is a unit slot. Each matched target is the same global symbol, exported by
the target owner at the link's actual valuation, with a sufficient spec. -/
def Internalizes {Request Hook Effect Place : Type}
    {units : List (TU Abi.Conv (Spec Request Hook))} {absoluteTags : List (NameBytes × Abi.Conv)}
    (link : Deployment Request Hook units absoluteTags)
    {shape : Shape Abi.Conv Effect} {policy : LinkPolicy Abi.Conv Effect Place}
    (cut : LinkWitness shape policy) (rank : Nat → Nat) : Prop :=
  ∀ slot u, units[slot]? = some u → ∀ i ∈ u.imports,
    ∃ b ∈ cut.bindings, b.wire.caller.owner = slot ∧ i.name = symbolBytes b.required.symbol ∧
      i.tag = .sysv64 ∧ b.required.abi = i.tag ∧ rank b.wire.target.owner < rank slot ∧
      ∃ provider, units[b.wire.target.owner]? = some provider ∧ ∃ e ∈ provider.exports,
        e.name = symbolBytes b.offered.symbol ∧ e.tag = b.offered.abi ∧ Spec.Sub e.spec i.spec ∧
        ∃ a, link.address e.name = some a

/-- Both routes identify the canonical API symbol with a SysV export at its
actual resolved address, in executable bytes owned by that unit. -/
structure ExportAt {Request Hook : Type} {units : List (TU Abi.Conv (Spec Request Hook))}
    {absoluteTags : List (NameBytes × Abi.Conv)} (link : Deployment Request Hook units absoluteTags) (symbol : NameBytes) (spec : Spec Request Hook) where
  slot : Nat
  unit : TU Abi.Conv (Spec Request Hook)
  row : Unit.Entry Abi.Conv (Spec Request Hook)
  address : Nat
  installed : units[slot]? = some unit
  exported : row ∈ unit.exports
  name : row.name = symbol
  abi : row.tag = .sysv64
  describes : row.spec = spec
  symbolAt : link.address symbol = some address
  owned : executable ((link.sections slot).filter (fun s => unit.owned.contains s.key.index)) address

variable {Request Method R IRHook Hook Obs : Type}

/-- One canonical method contract proved on Lir, with public observations
projected from the actual return and ordered receipts. -/
structure Canonical (Request Method R IRHook Obs : Type) where
  bag : Lir.Bag Method R
  installation : Lir.Installation R
  method : Method
  symbol : NameBytes
  watch : Request → Lir.FuncId → Option IRHook
  args : Request → List Word
  pre : Request → Lir.Memory → Prop
  observe : Request → Lir.Memory → List (Lir.Receipt IRHook) → List Word → Lir.Memory → Obs
  guarantee : Request → Obs → Prop

def Canonical.Contract [DecidableEq R] (ir : Canonical Request Method R IRHook Obs) : Prop :=
  ir.bag.Installed ir.installation ∧
  (∀ req, ir.bag.Imports ir.installation (ir.watch req)) ∧
  ∀ req mem, ir.pre req mem → ∃ f, ir.bag.entry ir.method = some f ∧
    ir.bag.MethodContract ir.installation (ir.watch req) f (ir.args req) mem
      (fun calls values out => ir.guarantee req (ir.observe req mem calls values out))

/-- The admission and observation maps may differ after relocation.
The postcondition also retains a build-specific representation invariant. -/
structure View (Request Hook Obs : Type) where
  pre : Request → Call Hook → Prop
  observe : Request → Call Hook → Return Hook → Obs
  represents : Request → Call Hook → Return Hook → Prop

def View.spec (view : View Request Hook Obs) (guarantee : Request → Obs → Prop) : Spec Request Hook :=
  ⟨view.pre, fun req c ret => view.represents req c ret ∧ guarantee req (view.observe req c ret)⟩

/-- Per-entry validation relates concrete x86 calls and returns to an installed
Lir method, with ABI restoration and a shared public observation. -/
structure Compiles [DecidableEq R] (ir : Canonical Request Method R IRHook Obs)
    (view : View Request Hook Obs) (address : Nat) (image : Image) where
  input : Request → Call Hook → Lir.Memory → Prop
  entry : ∀ req c, (view.spec ir.guarantee).Admitted address image req c →
    List.Forall₂ Arg.matchesWord c.args (ir.args req) ∧
    ∃ mem, input req c mem ∧ ir.pre req mem
  simulation : ∀ req c mem f start,
    (view.spec ir.guarantee).Admitted address image req c → input req c mem →
    ir.bag.entry ir.method = some f → ir.installation.program.start f (ir.args req) mem = some start →
    Lir.Bag.ReturnValidation ir.bag ir.installation (ir.watch req) start (c.runs image) (c.runs image)
      (fun calls values out ret => returned c.state c.exit ret.2 ∧ view.represents req c ret ∧
        view.observe req c ret = ir.observe req mem calls values out)

end Silmaril.Machine.Link.SysVBag
