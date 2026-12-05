module

public import Silmaril.Cerberus.Core.BoundSequence.Defs
import Silmaril.Proofs.Cerberus.Core.BoundSequence

@[expose] public section
namespace Silmaril.Cerberus.Core.BoundSequence
open Dynamics

theorem enterStrong (file : Program) (labels : Labels) (m : Mem.Concrete.State)
    (ann : List Annot) (pat : Pattern Sym) (rhs tail : EE) (env : Env) (k : List Frame) :
    request file labels ⟨.effectExpr (.mk ann (.sseq pat rhs tail)) env, k, m⟩ =
      .next (.effectExpr rhs env) (.strongBind pat tail env :: k) :=
  Proofs.enterStrong file labels m ann pat rhs tail env k

theorem enterBound (file : Program) (labels : Labels) (m : Mem.Concrete.State)
    (ann : List Annot) (rhs : EE) (env : Env) (k : List Frame) :
    request file labels ⟨.effectExpr (.mk ann (.bound rhs)) env, k, m⟩ =
      .next (.effectExpr rhs env) (.bound :: k) :=
  Proofs.enterBound file labels m ann rhs env k

theorem finishBound (file : Program) (labels : Labels) (m : Mem.Concrete.State)
    (v : Val) (accesses : List Access) (k : List Frame) :
    request file labels ⟨.value v, .annotations accesses :: .bound :: k, m⟩ =
      .next (.value v) k :=
  Proofs.finishBound file labels m v accesses k

theorem finishStrong (file : Program) (labels : Labels) (m : Mem.Concrete.State)
    (v : Val) (pat : Pattern Sym) (tail : EE) (env : Env) (k : List Frame)
    (bs : Bindings) (matched : matchPattern pat v = some bs) :
    request file labels ⟨.value v, .strongBind pat tail env :: k, m⟩ =
      .next (.effectExpr tail (extendEnv bs env)) k :=
  Proofs.finishStrong file labels m v pat tail env k bs matched

/-- A resolved positive load makes the same memory request in the wrapper:
its frames retain the continuation but introduce no extra exclusion. -/
theorem load (file : Program) (labels : Labels) (m m' : Mem.Concrete.State)
    (ty : Ctype) (ptr : Mem.Concrete.Pointer) (v : Mem.Concrete.MemoryValue)
    (pat : Pattern Sym) (tail : EE) (env : Env) (k : List Frame)
    (allocation addr size : Int)
    (read : Mem.Concrete.loadTyped ⟨file.tagDefs, m.enumTypes⟩ m ty ptr = .ok (v, m'))
    (access : Mem.Concrete.accessTyped ⟨file.tagDefs, m.enumTypes⟩ m ty ptr = .ok (allocation, addr, size)) :
    request file labels ⟨.apply (.memory .load) [.ctype ty, .object (.pointer ptr)], frames pat tail env k, m⟩ =
      .memory "Load" m' (.value (.loaded (fromMemory v)))
        (.annotations [⟨k.findSome? (fun | .excluded n => some n | _ => none), [], false, addr, size⟩] ::
          frames pat tail env k) :=
  Proofs.load file labels m m' ty ptr v pat tail env k allocation addr size read access

end Silmaril.Cerberus.Core.BoundSequence
