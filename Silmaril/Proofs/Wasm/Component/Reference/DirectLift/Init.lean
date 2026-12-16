module

public import Silmaril.Wasm.Component.Reference.DirectLift.Init.Defs
import Silmaril.Wasm.Component.Reference.DirectLift.Thms
import Silmaril.Wasm.Component.Reference.DirectLift.Root.Thms
import Silmaril.Wasm.Component.Reference.Embedding.Thms

public section

namespace Silmaril.Proofs.Wasm.Component.Reference.DirectLift

open Silmaril.Wasm Silmaril.Wasm.Component Silmaril.Wasm.Component.Canon Silmaril.Wasm.Component.Engine
  Silmaril.Wasm.Component.Instantiate Silmaril.Wasm.Component.Machine
  Silmaril.Wasm.Component.Reference Silmaril.Wasm.Component.Reference.DirectLift
  Silmaril.Wasm.Component.Runtime Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.Component.Validation (CoreTypeSlot)
open Silmaril.Wasm.Numerics (Profile)
open Silmaril.Wasm.Game Silmaril.Wasm.SingleThreaded

private theorem resolveSignature (w : DirectWire) (f : Frame Root.engine) :
    resolveFuncType? f w.signature = some w.liftType := by
  have params : ∀ xs : List (String × Syntax.Prim),
      (xs.map fun (name, ty) => (name, Syntax.VT.prim ty)).mapM
        (fun (name, ty) => (name, ·) <$> resolveValType? f ty) =
          some (xs.map fun (name, ty) => (name, primType ty)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      rw [List.map_cons, List.mapM_cons, ih, List.map_cons]
      rfl
  unfold DirectWire.signature DirectWire.liftType resolveFuncType?
  dsimp only
  rw [params]
  cases w.result <;> rfl

private noncomputable def start (w : DirectWire) (types : List (CoreTypeSlot Root.engine.ExternType)) : Root.State :=
  { frame := { Frame.empty with coreModules := [w.provider], coreTypes := types } }

private noncomputable def finish {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} (data : w.Prepared P shared addr)
    (types : List (CoreTypeSlot Root.engine.ExternType)) : Root.State :=
  { frame := { w.providerFrame data.providerInst with
      coreInstances := [(core3P P).exports data.providerInst, (core3P P).exports data.consumerInst]
      coreTypes := types
      coreFuncs := [addr]
      types := [.func w.liftType]
      funcs := [⟨0⟩, ⟨0⟩] }
    shared
    funcs := [.lifted addr w.liftType {} ⟨0⟩]
    exports := w.exportMap }

private theorem prepareTail {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} (data : w.Prepared P shared addr)
    (types : List (CoreTypeSlot Root.engine.ExternType)) (args : Root.Args) :
    w.component.tail.foldlM (Root.step? args) (start w types) = some (finish data types) := by
  have noImports : coreImportsFor? (E := Root.engine) (start w types).shared w.provider []
      (start w types).frame = some [] := by
    unfold coreImportsFor?
    erw [data.providerImports]
    rfl
  let producer : Root.State :=
    { frame := { (start w types).frame with coreInstances := [(core3P P).exports data.providerInst] }
      shared := data.providerStore }
  let consumer : Root.State :=
    { frame := { w.providerFrame data.providerInst with
        coreInstances := [(core3P P).exports data.providerInst, (core3P P).exports data.consumerInst]
        coreTypes := types }
      shared }
  have hp : Root.step? args (start w types) (.coreInstance (.instantiate 0 [])) = some producer :=
    Root.step?_instance rfl noImports data.provide
  let linked := { producer with frame.coreModules := [w.provider, w.consumer] }
  have hc : Root.step? args linked (.coreInstance (.instantiate 1 [(w.importModule, 0)])) =
      some consumer := Root.step?_instance rfl data.resolve data.consume
  unfold DirectWire.component
  rw [List.tail_cons, List.foldlM_cons, hp]
  change (Root.step? args linked (.coreInstance (.instantiate 1 [(w.importModule, 0)]))).bind _ = _
  rw [hc]
  let named := { consumer with frame.coreFuncs := [addr] }
  have ha : Root.step? args consumer (.alias (.coreExport 1 w.coreName .func)) = some named := by
    change ((lookupExport? ((core3P P).exports data.consumerInst) w.coreName).bind _) = _
    rw [data.lookup]
    rfl
  change (Root.step? args consumer (.alias (.coreExport 1 w.coreName .func))).bind _ = _
  rw [ha]
  have ft : Root.step? args named (.type (.func w.signature)) =
      some { named with frame.types := [.func w.liftType] } := by
    change ((resolveFuncType? named.frame w.signature).bind _) = _
    rw [resolveSignature]
    rfl
  change (Root.step? args named (.type (.func w.signature))).bind _ = _
  rw [ft]
  rfl

theorem instantiates_iff {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} {prof : ProfileKind} {cfg : Machine.Config (core3P P) Unit} {owner : InstId}
    {exports : List (String × FuncId)} (data : w.Prepared P shared addr) :
    Instantiates prof (refHost P).hr (D P) (initConfig ()) w.component [] cfg owner exports ↔
      cfg = w.ready shared addr ∧ owner = ⟨0⟩ ∧ exports = w.exportMap := by
  have h : Root.prepare? w.component [] = some (finish data []) := prepareTail data [] []
  exact Root.instantiates_iff h

theorem instantiates_import_iff {w : DirectWire} {P : Profile} {shared : Store (CanonHost (core3P P))}
    {addr : Nat} {prof : ProfileKind} {cfg : Machine.Config (core3P P) Unit} {owner : InstId}
    {exports : List (String × FuncId)} (decls : List Syntax.CoreModuleDecl)
    (data : w.Prepared P shared addr) :
    Instantiates prof (refHost P).hr (D P) (initConfig ()) (w.importing decls) (w.moduleArg P) cfg owner exports ↔
      cfg = w.ready shared addr ∧ owner = ⟨0⟩ ∧ exports = w.exportMap := by
  have h : Root.prepare? (w.importing decls) (w.moduleArg P) = some (finish data [.module_ ⟨[], []⟩]) := by
    let args : Root.Args := [(w.importModule, .coreModule w.provider)]
    let pre : Root.State := { frame := { Frame.empty with coreTypes := [.module_ ⟨[], []⟩] } }
    have supplied : Root.step? args pre (.import_ { name := w.importModule } (.coreModule 0)) =
        some (start w [.module_ ⟨[], []⟩]) :=
      Root.step?_import (m := w.provider) (by simp [args])
    change (Root.step? args pre (.import_ { name := w.importModule } (.coreModule 0))).bind _ = _
    rw [supplied]
    exact prepareTail data [.module_ ⟨[], []⟩] args
  exact Root.instantiates_iff h

theorem terminalReadbackOfInstantiation {w : DirectWire} {P : Profile} {I : ScalarInstance}
    {shared : Store (CanonHost (core3P P))} {x : SimpleExport} {args : List Silmaril.Wasm.Component.Val}
    {question : I.F.Op} {prof : ProfileKind} {cfg final : Machine.Config (core3P P) Unit}
    {owner : InstId} {exports : List (String × FuncId)} {func : FuncId} {call : Nat} {out : CallOutcome}
    (data : w.Prepared P shared (I.addr question.1)) (abi : Boundary I shared x args question)
    (signature : w.liftType = liftedFt x)
    (init : Instantiates prof (refHost P).hr (D P) (initConfig ()) w.component [] cfg owner exports)
    (named : exports.lookup x.name = some func)
    (ran : Calls prof (refHost P).hr (D P) cfg ⟨call⟩ func (args.map toRefVal) final out) :
    ∃ (core : Execution.Core.Config Nat) (result : Result) (answer : I.F.Ar question),
      Entry.Finishes P Det.noHost
        (invoke (Store.mapH (fun _ => 0) shared) (I.addr question.1) question.2.val) core result ∧
      answer.toResult = result ∧ Reports x out result ∧
      core.store = Store.mapH (fun _ => 0) final.core ∧
      I.Activation P (Store.mapH (fun _ => 0) shared)
        [.inr (.ask question), .inr (.ans question answer)] core.store := by
  obtain ⟨rfl, rfl, rfl⟩ := (instantiates_iff data).1 init
  have functionZero : func = ⟨0⟩ := by
    simp only [DirectWire.exportMap, List.lookup_cons] at named
    split at named
    · exact (Option.some.inj named).symm
    · cases named
  subst func
  have fresh : Garb.Fresh (emptyGarb P) call := by
    constructor <;> intro item member <;> cases member
  refine terminalReadback abi (.inl rfl) fresh ⟨⟨0⟩, named, ?_, ran⟩
  change some (CFuncInst.lifted (E := core3P P) (I.addr question.1) w.liftType {} ⟨0⟩) = _
  rw [signature]

end Silmaril.Proofs.Wasm.Component.Reference.DirectLift
