module

public import Silmaril.Logic.Lem.Library.Basic.Operations
public import Silmaril.Logic.Lem.Library.Structural.Views

/-! # The two Isabelle option tests printed by Maybe.lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe
open Core Elaboration

inductive Comparison where
  | isJust | isNothing
  deriving DecidableEq

namespace Comparison

def name : Comparison → String
  | .isJust => "isJust"
  | .isNothing => "isNothing"

def present : Comparison → Bool
  | .isJust => true
  | .isNothing => false

def subject (r : Comparison) : Key := ["Maybe", r.name]

/-- Exact operand order and free canonical names inside the parentheses. -/
def operands (ns : Namespace) (x : String) : Surface.ExprNode → Bool
  | .paren ⟨_, .app ⟨_, .app ⟨_, .ident ⟨eq, []⟩⟩ ⟨_, .ident ⟨y, []⟩⟩⟩ ⟨_, .ident ⟨n, []⟩⟩⟩ =>
    eq.val == Basic.Op.structural.name && x != eq.val && ns.values.lookup eq.val == some Basic.Op.structural.key &&
    x == y.val && n.val == "Nothing" && x != n.val && ns.constructorAt [n.val] == some ["Maybe", "Nothing"]
  | _ => false

def read (ns : Namespace) (x : String) : Surface.ExprNode → Option Comparison
  | .app ⟨_, .ident ⟨f, []⟩⟩ e =>
    if f.val == "not" && x != f.val && ns.values.lookup f.val == some ["Bool", "not"] && operands ns x e.val
    then some .isJust else none
  | e => if operands ns x e then some .isNothing else none

def scheme : Scheme := ⟨1, .arr (Maybe.ty (.param 0)) .bool⟩

def hasScheme (w : Frame) (k : Key) (s : Scheme) : Bool :=
  match w.lookup k with
  | some e => @decide (e.1 = s) (Adapter.sameScheme _ _)
  | none => false

/-- Check the preceding source definition and every global used by the printer. -/
def typed (r : Comparison) (w : Frame) : Bool :=
  (w.bodyAt r.subject).isSome && hasScheme w r.subject scheme &&
  hasScheme w ["Maybe", "Nothing"] ⟨1, Maybe.ty (.param 0)⟩ &&
  hasScheme w Basic.Op.structural.key Basic.Op.structural.scheme &&
  (!r.present || hasScheme w ["Bool", "not"] ⟨0, .arr .bool .bool⟩)

end Comparison
end Silmaril.Logic.Lem.Library.Structural.Maybe
