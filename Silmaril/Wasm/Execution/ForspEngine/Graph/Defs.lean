module

public import Silmaril.Wasm.Execution.ForspEngine.Defs
public import Silmaril.Calculi.Forsp.Defs

/-! # Interpreting a resident Forsp heap as objects and persistent environments -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForspEngine

/-- The native and provider tables have separate index spaces. -/
inductive Prim where
  | native (op : Cell)
  | linked (index : Cell)
  deriving DecidableEq, Repr

namespace Graph

open Calculi

abbrev Value := Forsp.Obj Atom Int64 Prim
abbrev Env := Forsp.Env Atom Int64 Prim

/-- Both slots of a non-sentinel node lie within the published heap. The
addition in this condition cannot wrap around at the end of memory32. -/
structure Allocated (limit : Cell) (h : Handle) : Prop where
  lower : base.toNat ≤ h.toNat
  even : h.toNat % 2 = 0
  upper : h.toNat + 1 < limit.toNat

structure HasTag (mem : Heap) (limit : Cell) (h : Handle) (tag : Tag) : Prop where
  allocated : Allocated limit h
  code : (mem h).tag = tag.code

/-- Existing nodes, including the sentinel, can be shared across allocations. -/
structure Extends (mem : Heap) (limit : Cell) (mem' : Heap) (limit' : Cell) : Prop where
  le : limit.toNat ≤ limit'.toNat
  nil : mem' 0 = mem 0
  old : ∀ {h}, Allocated limit h → mem' h = mem h

mutual
  /-- A finite unfolding. Distinct edges can share a subtree. Labels are
  stored in the node and are independent of the physical handle. -/
  inductive ValueRep (mem : Heap) (limit : Cell) : Handle → Value → Prop where
    | nil : mem 0 = Node.nil → ValueRep mem limit 0 .nil
    | sym {h} : HasTag mem limit h .sym → ValueRep mem limit h (.sym (mem h).x)
    | data {h} : HasTag mem limit h .data → ValueRep mem limit h (.data (mem h).number)
    | native {h} : HasTag mem limit h .prim → ValueRep mem limit h (.prim (.native (mem h).x))
    | linked {h} : HasTag mem limit h .linked → ValueRep mem limit h (.prim (.linked (mem h).x))
    | pair {h a d} : HasTag mem limit h .pair → ValueRep mem limit (mem h).x a →
        ValueRep mem limit (mem h).y d → ValueRep mem limit h (.pair a d (mem h).z.toNat)
    | closure {h body env} : HasTag mem limit h .closure → ValueRep mem limit (mem h).x body →
        EnvRep mem limit (mem h).y env → ValueRep mem limit h (.closure body env (mem h).z.toNat)

  /-- Binding nodes retain the whole ordered lexical history, including
  shadowed names. A closure points to the history at creation. -/
  inductive EnvRep (mem : Heap) (limit : Cell) : Handle → Env → Prop where
    | nil : mem 0 = Node.nil → EnvRep mem limit 0 []
    | bind {h v tail} : HasTag mem limit h .binding → ValueRep mem limit (mem h).y v →
        EnvRep mem limit (mem h).z tail → EnvRep mem limit h (((mem h).x, v) :: tail)
end

/-- Head first at input, newest first at output. -/
inductive Chain (mem : Heap) (limit : Cell) (tag : Tag) : Handle → List Value → Prop where
  | nil : mem 0 = Node.nil → Chain mem limit tag 0 []
  | cons {h v tail} : HasTag mem limit h tag → ValueRep mem limit (mem h).x v →
      Chain mem limit tag (mem h).y tail → Chain mem limit tag h (v :: tail)

abbrev InputRep (mem : Heap) (limit : Cell) := Chain mem limit .input

def OutputRep (mem : Heap) (limit : Cell) (h : Handle) (vs : List Value) : Prop :=
  Chain mem limit .output h vs.reverse

end Graph
end Silmaril.Wasm.Execution.ForspEngine
