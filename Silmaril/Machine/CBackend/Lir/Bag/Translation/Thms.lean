module

public import Silmaril.Machine.CBackend.Lir.Bag.Translation.Defs
import Silmaril.Proofs.Machine.CBackend.Lir.Bag.Translation.Transfer
import Silmaril.Proofs.Machine.CBackend.Lir.Bag.Translation.Internalize

@[expose] public section
namespace Silmaril.Machine.Lir.Bag

variable {Method R Hook Target : Type} [DecidableEq R]
  {bag : Lir.Bag Method R} {link : Installation R} {watch : FuncId → Option Hook}

/-- A per-build validation transfers a previously proved canonical contract. -/
theorem MethodContract.transfer {f args mem post} {scopedRun ambient : Target → Prop}
    {targetPost : Target → Prop} (canonical : bag.MethodContract link watch f args mem post)
    {resultRel : List (Receipt Hook) → List Word → Memory → Target → Prop}
    (validation : ∀ start, link.program.start f args mem = some start →
      ReturnValidation bag link watch start scopedRun ambient resultRel)
    (postcondition : ∀ calls values out result,
      resultRel calls values out result → post calls values out → targetPost result) :
    (∃ result, scopedRun result) ∧ ∀ result, ambient result → targetPost result :=
  Proofs.transfer canonical validation postcondition

/-- In a common Lir installation, make selected imports internal by including
their entire provider inventory. Only the receipts on those boundaries are
hidden. The instructions, return values, and final memory are unchanged. -/
theorem Run.internalize {combined : Lir.Bag Method R} (imports : bag.Imports link watch)
    (owners : ∀ {f}, bag.Owns f → combined.Owns f) (keep : FuncId → Bool)
    (provider : ∀ f hook, watch f = some hook → keep f = false →
      ∀ g ∈ link.provider f, combined.Owns g)
    {start calls values mem} (run : bag.Run link watch start calls values mem) :
    combined.Run link (fun f => if keep f then watch f else none)
      start (calls.filter fun r => keep r.target) values mem :=
  Proofs.internalize imports owners keep provider run

open Silmaril.Semantics.FunctionBag (Shape LinkPolicy LinkWitness)

omit [DecidableEq R] in
/-- Flattening a structural cut retains the actual numbered Lir bodies. -/
theorem ofInventory_flatten {ABI Effect Place Residual : Type} [DecidableEq ABI] [DecidableEq Effect]
    {shape : Shape ABI Effect} {policy : LinkPolicy ABI Effect Place}
    (cut : LinkWitness shape policy)
    (inventory : Silmaril.Semantics.FunctionBag.Bag shape (FuncId × Func R) Residual)
    (entry : Method → Option FuncId) :
    ofInventory (cut.flattenBag inventory) entry = ofInventory inventory entry := rfl

end Silmaril.Machine.Lir.Bag
