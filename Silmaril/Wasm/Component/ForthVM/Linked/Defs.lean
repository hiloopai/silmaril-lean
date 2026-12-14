module

public import Silmaril.Wasm.Binary.Core.Decode
public import Silmaril.Wasm.Component.ForthVM.Wrapper.Defs
public import Silmaril.Wasm.Component.Reference.DirectLift.Init.Defs
public import Silmaril.Wasm.Execution.ForthLinked.Instance
public import Silmaril.Wasm.Execution.ForthVM.Instance

/-! # Forth with a module-valued dictionary parameter -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent.Linked
open Component Component.Reference Component.Reference.DirectLift
open Engine Runtime Execution Execution.Core
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH)

def declarations : List Syntax.CoreModuleDecl :=
  [.type ForthLinked.wordSignature, .export_ "word" (.func ⟨0⟩)]

def wire (provider : Wasm.Module) : DirectWire :=
  ⟨provider, ForthLinked.module, "dict", "eval", "eval", [("a", .u32), ("ax", .u32)], some .s64⟩

/-- The imported form of a direct wire omits the provider definition.
Consequently the root component is independent of the dictionary. -/
def component : Core3Component := (wire {}).importing declarations

def wordType : Core3.ExtT :=
  ⟨.func ForthLinked.wordType, Wasm.Validation.ExternTypeOk.check_sound rfl⟩

def signature : Reference.ComponentType :=
  { Wrapper.signature with imports := [("dict", .module ⟨[], [("word", wordType)]⟩)] }

/-- Facts solely about the supplied Core module. No assumption about Forth,
the consumer instantiation, a call, or what a word computes. -/
structure Dictionary where
  module : Wasm.Module
  store : Store Empty
  inst : ModuleInst
  word : Nat
  noImports : module.imports = []
  prepared : Core3.prepareE? {} module [] = some (store, inst, none)
  exported : Instantiate.lookupExport? (Core3.instExports inst) "word" = some (.func word)
  typed : externAddrType? store (.func word) = some (.func ForthLinked.wordType)

namespace Dictionary

/-- Check a Core binary and produce a certificate usable in the institution.
Success includes agreement with the binary decoder. This does not execute a word. -/
def read? (bytes : ByteArray) : Option { d : Dictionary // Wasm.Binary.Core.decode? bytes = some d.module } :=
  match Wasm.Binary.Core.decode? bytes with
  | none => none
  | some m =>
    if hi : m.imports = [] then
      match hp : Core3.prepareE? ({} : Store Empty) m [] with
      | some (s, i, none) =>
        match he : Instantiate.lookupExport? (Core3.instExports i) "word" with
        | some (.func a) =>
          if ht : externAddrType? s (.func a) = some (.func ForthLinked.wordType) then
            some ⟨⟨m, s, i, a, hi, hp, he, ht⟩, rfl⟩
          else none
        | _ => none
      | _ => none
    else none

/-- Both Core instances share one store. The consumer appends its entry
at the first free function address. -/
def entry (d : Dictionary) : Nat := d.store.funcs.length

def state (d : Dictionary) (H : Type) : Store H :=
  ForthLinked.linked (Store.mapH Empty.elim d.store) d.word

def scalar (d : Dictionary) : Game.ScalarInstance :=
  ⟨[], [ForthVM.entryType], [d.entry], d.state Nat⟩

def question (d : Dictionary) (code input : ForthVM.Cell) : d.scalar.F.Op :=
  ⟨⟨0, by simp [scalar]⟩, [.i32 code, .i32 input],
    .cons ⟨code, rfl⟩ (.cons ⟨input, rfl⟩ .nil)⟩

end Dictionary

/-- Instantiate the open component with the module, look up the runtime
export, and observe a stock component call and its final Core store. -/
def Reaches (P : Numerics.Profile) (prof : ProfileKind) (provider : Wasm.Module)
    (code input : ForthVM.Cell) (out : CallOutcome) (store : Store Nat) : Prop :=
  ∃ cfg owner exports f final,
    Instantiates prof (refHost P).hr (refHost P).dispatch (initConfig ()) component
      [("dict", .coreModule provider)] cfg owner exports ∧ exports.lookup "eval" = some f ∧
    Calls prof (refHost P).hr (refHost P).dispatch cfg ⟨0⟩ f
      [.int .u32 code.toNat, .int .u32 input.toNat] final out ∧
    store = Store.mapH (fun _ => 0) final.core

end Silmaril.Wasm.ForthVMComponent.Linked
