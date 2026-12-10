module

public import Silmaril.Calculi.ForspMeta.Program
public import Silmaril.Calculi.ForspSyntax.Eval

/-! # Different guest primitive sets for the same Forsp interpreter -/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta.Demo
open Forsp

/-- All 17 reference primitives, labelled objects and object I/O. -/
def reference (n : Nat) (file : String) :
    Except ForspSyntax.ReadError (Option ForspSyntax.FileResult) :=
  ForspSyntax.evalFile {} ForspSyntax.reference (fun body input =>
    interpret Reference.rules Reference.handler n (Reference.start body input)) file

/-- The primitive type has only two constructors. There is no I/O or
arithmetic, and allocation is structural. -/
def bindingsOnly (n : Nat) (file : String) :
    Except ForspSyntax.ReadError (Option (ListResult String Int64 ForspSyntax.Binding Unit)) :=
  ForspSyntax.evalFile {} ForspSyntax.reference (fun body _ =>
    interpret { quote := "quote" } ForspSyntax.Binding.handler n
      (.start body (ForspSyntax.Binding.env id) [] ())) file

/-- Capture 1, shadow it with 2, then bind 3 locally. -/
def lexical : String := "(1 $x (x 3 $x x) $f 2 $x f x)"

/-- Explicit self-application. Only the selected thunk is entered. -/
def factorial : String := r#"(
  ($loop $n
    (1) (^n 1 - ^loop loop ^n *) ^n 0 eq cswap $branch $_ branch
  ) $product
  5 ^product product print
)"#

namespace Requests

/-- A third alphabet, with higher-order requests and an observable counter. -/
inductive Prim where
  | enter | call | pop | stop
  deriving Repr, BEq

def rules : Rules String Nat := { quote := "lit" }

def handler : ListHandler String Nat Prim Nat := fun p st =>
  match p, st.stack with
  | .enter, body :: stack =>
    (.compute body, { st with stack, env := ("x", .data 1) :: st.env, world := st.world + 1 })
  | .call, v :: stack => (.force v, { st with stack })
  | .pop, _ => popName st
  | .stop, _ => (.fail (.primitive "stop"), { st with world := st.world + 1 })
  | _, _ => (.fail .underflow, st)

/-- Compute raw code in a local scope. Then force a primitive literal.
The caller must see the x installed by enter, while the inner x stays local. -/
def program : ListConfig String Nat Prim Nat :=
  let body := Obj.list [.data 2, .sym "lit", .sym "x", .sym "pop", .sym "x"]
  .start (Obj.list [.sym "lit", body, .sym "enter", .sym "x", .prim .stop, .sym "call"])
    [("enter", .prim .enter), ("call", .prim .call), ("pop", .prim .pop)] [] 0

end Requests
end Silmaril.Calculi.ForspMeta.Demo
