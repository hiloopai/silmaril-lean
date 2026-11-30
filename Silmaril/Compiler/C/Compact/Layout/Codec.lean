module

public import Silmaril.Compiler.C.Compact.Layout.Defs
public import Silmaril.Cerberus.Ail.Codec.Defs

@[expose] public section
namespace Silmaril.Compiler.C.Compact.Layout

open Silmaril.Cerberus.Cabs.Wire

def Slab.tag : Slab → String
  | .pair => "pair"
  | .padded => "padded"

def SignedType.tag : SignedType → String
  | .schar => "schar"
  | .sint => "sint"

def decodeSlab : Sx → Except String Slab
  | .atom "pair" => .ok .pair
  | .atom "padded" => .ok .padded
  | _ => .error "unsupported layout schema"

def decodeField : Sx → Except String Field
  | .atom "prefix" => .ok .prefix
  | .atom "value" => .ok .value
  | .atom "tail" => .ok .tail
  | _ => .error "unsupported direct field"

def decodeSignedType : Sx → Except String SignedType
  | .atom "schar" => .ok .schar
  | .atom "sint" => .ok .sint
  | _ => .error "unsupported signed element type"

def emitToken (text : String) (out : Out) : Out := out ++ text

def emitArrayOp (op : String) (ptr : ArrayPtr) (index : Int) (out : Out) : Out :=
  out |> open_ op |> arg (emitNat ptr.object) |> arg (emitNat ptr.displacement)
    |> arg (emitToken ptr.elem.tag) |> arg (emitInt index) |> close

def Expr.emit : Expr → Out → Out
  | .member ref name => fun out =>
      out |> open_ "member" |> arg (emitNat ref.object) |> arg (emitNat ref.tag)
        |> arg (emitToken ref.shape.tag) |> arg (emitToken name.name) |> close
  | .sizeof shape => fun out => out |> open_ "sizeof" |> arg (emitToken shape.tag) |> close
  | .offsetof shape name => fun out =>
      out |> open_ "offsetof" |> arg (emitToken shape.tag) |> arg (emitToken name.name) |> close
  | .offset ptr index => emitArrayOp "offset" ptr index
  | .read ptr index => emitArrayOp "read" ptr index
  | .local slot => fun out => out |> open_ "local" |> arg (emitNat slot) |> close

/-- Versioned expression encoding. Object bindings and memory are provided separately. -/
def Expr.encode (expr : Expr) : String :=
  "" |> open_ "compact-c-layout-lp64-v1" |> arg (Expr.emit expr) |> close |> (·.push '\n')

def decodeArrayOp (ctor : ArrayPtr → Int → Expr)
    (object displacement elem index : Sx) : Except String Expr := do
  return ctor ⟨← decodeNat object, ← decodeSignedType elem, ← decodeNat displacement⟩ (← decodeInt index)

def decodeExpr : Sx → Except String Expr
  | .node op args =>
    match op, args.toList with
    | "member", [object, tag, shape, name] => do
      return .member ⟨← decodeNat object, ← decodeNat tag, ← decodeSlab shape⟩ (← decodeField name)
    | "sizeof", [shape] => return .sizeof (← decodeSlab shape)
    | "offsetof", [shape, name] => return .offsetof (← decodeSlab shape) (← decodeField name)
    | "offset", [object, displacement, elem, index] =>
      decodeArrayOp .offset object displacement elem index
    | "read", [object, displacement, elem, index] =>
      decodeArrayOp .read object displacement elem index
    | "local", [slot] => return .local (← decodeNat slot)
    | _, _ => throw "invalid compact layout expression"
  | _ => throw "expected compact layout expression"

/-- Strictly read one expression. Type, target identity and bounds are checked
by evaluation against the entry state. -/
def Expr.decode (text : String) : Except String Expr := do
  let .node "compact-c-layout-lp64-v1" args ← Silmaril.Cerberus.Cabs.Wire.read text.toUTF8
    | throw "expected compact-c-layout-lp64-v1 document"
  let [expr] := args.toList | throw "expected one compact layout expression"
  decodeExpr expr

end Silmaril.Compiler.C.Compact.Layout
