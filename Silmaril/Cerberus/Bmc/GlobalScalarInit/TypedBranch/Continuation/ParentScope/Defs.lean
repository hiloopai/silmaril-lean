module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope

open CoreAdapter

/-- Occurrences where the pinned action pass would execute its spawning
clause. A path is recorded even for an empty `Epar`. This covers virtual
inline children and all static alternatives, not just active nodes. -/
@[expose] def spawns (s : Scope) : Nat → Path → Body → Option (List Path)
  | 0, _, _ => none
  | n+1, p, .mk _ node => do
    let go := spawns s n
    let many := fun bs => do
      let xs ← bs.zipIdx.mapM (fun (b,i) => go (child p i) b)
      return xs.flatten
    match node with
    | .pure _ | .action _ | .memop .. => return []
    | .bound b | .let_ _ _ b => go (child p 0) b
    | .if_ _ l r | .sseq _ l r | .wseq _ l r =>
      return (← go (child p 0) l) ++ (← go (child p 1) r)
    | .save .. | .run .. => go (child p 0) (← s.expansion p)
    | .nd bs | .unseq bs => many bs
    | .case_ _ bs =>
      let xs ← bs.zipIdx.mapM (fun ((_,b),i) => go (child p i) b)
      return xs.flatten
    | .par bs => return p :: (← many bs)
    | _ => none

/-- Only the state fields relevant to the pin's thread operations. -/
structure State where
  current : Int
  supply : Int
  parents : Preexec.ActionMap.Parents

/-- Pinned `BmcConcActions.mk_initial` (`bmc_incremental.ml:4404–4407`). -/
@[expose] def initial : State := ⟨0,1,fun _ => none⟩

/-- Closed fragment of the thread transition. The pin's only writes to
these fields occur in the `Epar` clause. This interface deliberately does
not execute a spawning trace. -/
@[expose] def unchanged (st : State) : List Path → Option State
  | [] => some st
  | _ :: _ => none

/-- The effect walk for `Syntax.body` is included, not just the reader.
The global pass precedes the reader; both use the initially empty scope. -/
@[expose] def check (g : Syntax) (s : Scope) (n : Nat) (p : Path) (body : Body) : Option State := do
  let st ← unchanged initial (← spawns s 6 [] g.body)
  unchanged st (← spawns s n p body)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope
