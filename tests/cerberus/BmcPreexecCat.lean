module

public import Silmaril.Cerberus.Bmc.Preexec.Source.Defs
public import Silmaril.Cerberus.Bmc.PreexecCat.Thms

@[expose] public section

namespace Silmaril.Tests.Cerberus.BmcPreexecCat

open Silmaril.Cerberus.Bmc.Preexec
open Silmaril.Cerberus.Bmc.PreexecCat
open Silmaril.Cerberus.Bmc.Cat

def source : SourceInput Bool :=
  { actions := [⟨55, .pos, fun _ => true, "parent"⟩, ⟨11, .pos, fun _ => true, "init1"⟩,
                ⟨90, .neg, id, "guarded child"⟩, ⟨43, .pos, fun _ => true, "init2"⟩,
                ⟨99, .pos, fun _ => true, "child"⟩, ⟨7, .pos, fun _ => true, "grandchild"⟩]
    initialThread := 0
    threadOf := fun
      | 11 | 43 => 0
      | 55 => 3
      | 90 | 99 => 7
      | _ => 8
    parent := fun
      | 7 => some 3
      | 8 => some 7
      | _ => none
    order := [(11, 43), (90, 99), (55, 90), (90, 55), (55, 7), (11, 55), (90, 7)]
    deps := ⟨[(55, 90), (90, 99), (99, 90)], [(11, 43), (11, 55)], [(90, 99), (55, 7)]⟩ }

def p : Preexecution Bool := source.build

-- Initial edges survive. Cross-thread order is not po; asw uses only direct parenthood
-- in either direction, and never creates an edge missing from the candidate list.
example : p.initialActions.map Action.id = [11, 43] := rfl
example : p.po = [(11, 43), (90, 99)] := rfl
example : p.asw = [(55, 90), (90, 55), (90, 7)] := rfl
example : (p.addr, p.data, p.ctrl) = ([(90, 99)], [(11, 43)], [(90, 99)]) := rfl

def extra : ExtraInputs :=
  { visible := (· != 99)
    set := fun s i => s == .r && i == 90
    rel := fun r i j => r == .po || (r == .rf && i == 55 && j == 90) }

def η (v : Bool) : Env (ids p).length := toEnv p v extra

def refs : Name → Matrix (ids p).length := fun _ _ _ => false

def child : Vertex p := actionIndex p 90 (by decide)
def second : Vertex p := actionIndex p 99 (by decide)
def init₁ : Vertex p := actionIndex p 11 (by decide)
def init₂ : Vertex p := actionIndex p 43 (by decide)
def parent : Vertex p := actionIndex p 55 (by decide)

example : idsUnique p := by
  change ([11, 43, 55, 90, 99, 7] : List ActionId).Nodup
  decide
example : (vertices (ids p).length).map (actionId p) = [11, 43, 55, 90, 99, 7] := rfl
example : child.val = 3 := rfl
example : actionId p child = 90 := rfl

example : (η false).active child = true ↔ Active p false 90 :=
  toEnv_active_iff p false extra child
example : (η false).baseRel .po child second = true ↔ Raw p.po 90 99 :=
  toEnv_raw_iff p false extra .po child second
example : (Expr.simple (.prim .po)).eval (η false) refs child second = true ↔
    Guarded p p.po false 90 99 :=
  toEnv_binding_iff p false extra .po refs child second

-- Activity affects a binding but not the raw relation, a classification, or the
-- presence of an initial event in the CAT universe. Visibility is separate.
example : (η false).baseRel .po child second = true := rfl
example : (η false).baseRel .po second child = false := rfl
example : (Expr.simple (.prim .po)).eval (η false) refs child second = false := rfl
example : (Expr.simple (.prim .po)).eval (η true) refs child second = true := rfl
example : (η false).baseSet .r child = true := rfl
example : (η false).baseRel .rf parent child = true := rfl
example : (η false).active init₁ = true := rfl
example : (η false).baseRel .data init₁ init₂ = true := rfl
example : (η false).visible init₁ = false := rfl
example : (η true).visible second = false := rfl
example : (η true).visible child = true := rfl

end Silmaril.Tests.Cerberus.BmcPreexecCat
