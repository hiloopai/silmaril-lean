module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainExecution

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain

open Core Core.Dynamics Core.MemoryTrace Guard
open Silmaril.Compile.Core.Verified.ConvInt

variable {p : TypedProfile.FileProjection} {loc : Loc} {marker : Option Nat} {ci : Sym}
  {source : Body} {raw : EE} {budget : Nat} {rows : List SourceRow}
  {file : Program} {labels : Labels} {id addr : Int}

theorem Spine.executeStores (c : Spine p loc marker ci source raw budget rows) (env : Env) (k : List Frame)
    (lookup : env.lookup p.global.name = some (.object (.pointer (.allocated id addr))))
    {m : Mem.Concrete.State} {old : Int} (init : Mem.Concrete.InitializedInt.Holds m id addr old) :
    ∃ mid, Local file labels false ⟨.effectExpr raw env,k,m⟩ (List.replicate c.stores.length "Store")
      ⟨.effectExpr c.readerRaw env,k,mid⟩ ∧ Mem.Concrete.InitializedInt.Holds mid id addr (c.last old) :=
  executeStoresProof c env k lookup init

/-- Run the checked prefix chain, then the checked guard and its selected
arm from the actual final prefix footprint, under the enclosing label map. -/
theorem Selected.complete {fuel : Nat} (q : Selected p fuel) (base : Env) {m : Mem.Concrete.State} {old : Int}
    (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ final, Run file labels (q.entry base id addr m)
      (List.replicate q.body.spine.stores.length "Store" ++ ["Load","Store","Load"])
      (definedReturn (q.body.spine.result old) final) ∧
      Mem.Concrete.InitializedInt.Holds final id addr (q.body.spine.result old) :=
  completeProof q base init integerRuntime loadedRuntime

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain
