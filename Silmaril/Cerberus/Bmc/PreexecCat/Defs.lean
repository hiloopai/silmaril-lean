module

public import Silmaril.Cerberus.Bmc.Preexec.Defs
public import Silmaril.Cerberus.Bmc.Cat.Defs

/-! Reindex a guarded pre-execution as a CAT environment without constructing witnesses. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.PreexecCat

open Preexec Cat

variable {σ : Type}

abbrev Vertex (p : Preexecution σ) := Fin (ids p).length

/-- Initial-list order, then ordinary-list order; not arithmetic on action IDs. -/
def actionId (p : Preexecution σ) (a : Vertex p) : ActionId := (ids p)[a.val]

def actionIndex (p : Preexecution σ) (id : ActionId) (h : id ∈ ids p) : Vertex p :=
  ⟨(ids p).idxOf id, List.idxOf_lt_length_of_mem h⟩

/-- Caller-supplied raw CAT inputs in the original ID space. The adapter excludes
initial actions from extraction eligibility; the caller may hide additional actions.
The usual `Env.baseSet` and `Env.baseRel` computed cases still apply. -/
structure ExtraInputs where
  visible : ActionId → Bool
  set : BaseSet → ActionId → Bool
  rel : BaseRel → ActionId → ActionId → Bool

def catPrimitive : RawPrimitive → BaseRel
  | .po => .po
  | .asw => .asw
  | .addr => .addr
  | .data => .data
  | .ctrl => .ctrl

/-- Transfer raw relations without testing guards. CAT's evaluator applies activity
where required. Both partitions are in the universe even when not visible. -/
def toEnv (p : Preexecution σ) (v : σ) (extra : ExtraInputs) : Env (ids p).length :=
  { active := fun a => activeB p v (actionId p a)
    visible := fun a =>
      let id := actionId p a
      !(p.initialActions.any fun i => i.id == id) && extra.visible id
    set := fun s a => extra.set s (actionId p a)
    rel := fun r a b =>
      let i := actionId p a
      let j := actionId p b
      match r with
      | .po => rawB (p.rawEdges .po) i j
      | .asw => rawB (p.rawEdges .asw) i j
      | .addr => rawB (p.rawEdges .addr) i j
      | .data => rawB (p.rawEdges .data) i j
      | .ctrl => rawB (p.rawEdges .ctrl) i j
      | r => extra.rel r i j }

end Silmaril.Cerberus.Bmc.PreexecCat
