module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChain

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain

open Core Core.Dynamics

variable {p : TypedProfile.FileProjection} {loc : Loc} {marker : Option Nat} {ci : Sym}
  {source : Body} {raw : EE} {budget : Nat} {rows : List SourceRow}

theorem Spine.typedScan (c : Spine p loc marker ci source raw budget rows) : sites budget [] source = some rows :=
  typedScanProof c

theorem Spine.erasedScan (c : Spine p loc marker ci source raw budget rows) : sites budget [] raw = some rows :=
  rawScanProof c

theorem Spine.erased (c : Spine p loc marker ci source raw budget rows) : erase budget source = some raw := eraseProof c

theorem Spine.scanBudget (c : Spine p loc marker ci source raw budget rows) : budget = 128 + c.stores.length := budgetProof c

theorem Spine.readerRaw_eq (c : Spine p loc marker ci source raw budget rows) : c.readerErased.body = c.readerRaw := by
  induction c with
  | ending _ => rfl
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem Spine.inventory (c : Spine p loc marker ci source raw budget rows) :
    rows = c.stores.map (fun (path,_) => (path,.pos,.store .na)) ++
      (ReaderRows c.reader).map (fun r => (c.readerPath ++ r.1,r.2)) := inventoryProof c

theorem Spine.lastStore (c : Spine p loc marker ci source raw budget rows) (old : Int) :
    c.last old = (c.stores.getLast?.map Prod.snd).getD old := lastProof c old

/-- The initial map is always that of the enclosing erased procedure. The
checked prefix children contribute no labels, so the reader sees that map. -/
theorem Selected.stack_eq {fuel : Nat} (q : Selected p fuel) :
    q.stack = [.procedureReturn (Map.ofList (saves q.body.spine.readerErased.body).reverse)] := by
  rw [q.body.spine.readerRaw_eq]
  exact congrArg (fun xs => [Frame.procedureReturn (Map.ofList xs.reverse)]) (savesProof q.body.spine)

theorem Selected.readerEntry_eq {fuel : Nat} (q : Selected p fuel) (base : Env) (id addr : Int) (m : Mem.Concrete.State) :
    (⟨.effectExpr q.body.spine.readerRaw (slotEnv p base id addr),q.stack,m⟩ : State) =
      q.body.spine.readerErased.entry base m id addr := by
  rw [q.stack_eq, ← q.body.spine.readerRaw_eq]
  rfl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain
