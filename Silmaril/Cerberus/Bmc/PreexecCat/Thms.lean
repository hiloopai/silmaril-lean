module

public import Silmaril.Cerberus.Bmc.PreexecCat.Defs
import Silmaril.Cerberus.Bmc.Preexec.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.PreexecCat

open Preexec Cat

variable {σ : Type}

theorem actionId_mem (p : Preexecution σ) (a : Vertex p) : actionId p a ∈ ids p :=
  List.getElem_mem a.isLt

theorem actionId_actionIndex (p : Preexecution σ) (id : ActionId) (h : id ∈ ids p) :
    actionId p (actionIndex p id h) = id :=
  List.getElem_idxOf _

/-- Under unique IDs the two maps identify all vertices with exactly the IDs of `p`. -/
theorem actionIndex_actionId (p : Preexecution σ) (h : idsUnique p) (a : Vertex p) :
    actionIndex p (actionId p a) (actionId_mem p a) = a :=
  Fin.ext (List.Nodup.idxOf_getElem h a.val a.isLt)

theorem toEnv_active_iff (p : Preexecution σ) (v : σ) (extra : ExtraInputs) (a : Vertex p) :
    (toEnv p v extra).active a = true ↔ Active p v (actionId p a) :=
  activeB_iff p v (actionId p a)

theorem toEnv_raw_iff (p : Preexecution σ) (v : σ) (extra : ExtraInputs) (r : RawPrimitive)
    (a b : Vertex p) :
    (toEnv p v extra).baseRel (catPrimitive r) a b = true ↔
      Raw (p.rawEdges r) (actionId p a) (actionId p b) := by
  cases r <;> exact List.contains_iff_mem

/-- A simple CAT binding of a supplied primitive uses active endpoints. -/
theorem toEnv_binding_iff (p : Preexecution σ) (v : σ) (extra : ExtraInputs) (r : RawPrimitive)
    (ρ : Name → Matrix (ids p).length) (a b : Vertex p) :
    (Expr.simple (SimpleExpr.prim (catPrimitive r))).eval (toEnv p v extra) ρ a b = true ↔
      Guarded p (p.rawEdges r) v (actionId p a) (actionId p b) := by
  cases r <;> exact guardedB_iff p _ v _ _

end Silmaril.Cerberus.Bmc.PreexecCat
