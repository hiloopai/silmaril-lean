module

public import Silmaril.Logic.Lem.Classes.Source.Defs

/-! # Dictionary passing for Eq bool and Eq (list 'a)

The three primitives have local shallow implementations. Instance methods
and the constrained use of listEqualBy are checked Core definitions.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Examples
open Core

abbrev cmp {n : Nat} (a : Ty n) : Ty n := .arr a (.arr a .bool)

inductive Prim : Core.Scheme → Type where
  | equiv : Prim ⟨0, cmp .bool⟩
  | neg : Prim ⟨0, .arr .bool .bool⟩
  | listEqualBy : Prim ⟨1, .arr (cmp (.param 0)) (cmp (.list (.param 0)))⟩

def listEqualBy {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEqualBy eq xs ys
  | _, _ => false

def primitives {T : TypeModel} : Model ⟨Prim⟩
  | _, .equiv, _ => fun (x y : Bool) => x == y
  | _, .neg, _ => Bool.not
  | _, .listEqualBy, _ => listEqualBy

def initial : Elaboration.World where
  frag := Elaboration.World.initial.frag.sum ⟨Prim⟩
  data := Elaboration.World.initial.data.comp Hom.left
  lists := Elaboration.World.initial.lists.comp Hom.left
  lookup := fun _ => none
  model := fun [_] => Elaboration.World.initial.model.sum primitives

abbrev Globals (F : Fragment) := String → Option (Elaboration.Entry (source F))

/-- Example-only input adapter for variable binders and applications. The
caller explicitly supplies every visible global. Reject all other syntax. -/
def expr {F : Fragment} (globals : Globals F) :
    Nat → (locals : List String) → Surface.Expr → Option (Inference.Expr (source F) locals.length)
  | 0, _, _ => none
  | k + 1, ls, t =>
    match t.val with
    | .ident ⟨x, []⟩ => do
      if let some i := ls.finIdxOf? x.val then return .var i
      let ⟨_, u⟩ ← globals x.val
      return .global u
    | .paren e => expr globals k ls e
    | .lit (.bool v) => some (.bool v)
    | .app f x => do return .app (← expr globals k ls f) (← expr globals k ls x)
    | .lambda (p :: ps) body => do
      guard (Elaboration.distinct (p :: ps))
      let (x, none) ← Elaboration.simple p | none
      return .lam (← expr globals k (x.val :: ls) (Elaboration.curry ps body))
    | _ => none

def boolGlobals : Globals initial.frag
  | "equiv" => some ⟨_, .plain (.inr Prim.equiv)⟩
  | "not" => some ⟨_, .plain (.inr Prim.neg)⟩
  | _ => none

local instance : TypeModel := TypeModel.unit

/-- Run both methods via the derived list instance. The supplied declarations
can come directly from the upstream basic_classes and list files. -/
def runEq (cls boolInst helper listInst : Surface.Decl) (xs ys : List Bool) : Option (Bool × Bool) := do
  let c ← (Source.readClass 32 ["Basic_classes"] cls).toOption
  let equal ← Source.method? c .ocaml "isEqual"
  let unequal ← Source.method? c .ocaml "<>"
  let lookup := fun p => if Elaboration.components p == ["Eq"] then some c.val else none
  let b ← (Source.readInstance lookup 32 boolInst).toOption
  let l ← (Source.readInstance lookup 32 listInst).toOption
  let B : Backend initial.frag := ⟨initial.data, [], 8⟩
  let boolDef ← b.val.factory B (fun _ => expr boolGlobals 32 [])
  let w₁ := initial.extend ["eqBool"] _ boolDef
  let (B₁, _) ← b.val.install initial B boolDef ["eqBool"]
  let .value (.inline .all binding) := helper.val | none
  let (name, rhs) ← Elaboration.bindingRhs binding
  guard (name.val == "listEqual")
  let helpers : Globals w₁.frag := fun x =>
    if x == "listEqualBy" then some ⟨_, .plain (.inl (.inr Prim.listEqualBy))⟩
    else (Source.method? c .ocaml x).map fun i => ⟨_, .method c.val i⟩
  let ⟨q, defn⟩ ← B₁.infer (← expr helpers 32 [] rhs)
  guard (q.needs.length == 1)
  let w₂ := w₁.extend ["listEqual"] _ defn
  let B₂ : Backend w₂.frag := B₁.map Hom.left
  let globals : Globals w₂.frag := fun name =>
    match name with
    | "listEqual" => some ⟨_, .qualified q (.inr .fresh)⟩
    | "not" => some ⟨_, .plain (.inl (.inl (.inr Prim.neg)))⟩
    | _ => none
  let listDef ← l.val.factory B₂ (fun _ => expr globals 32 [])
  let w₃ := w₂.extend ["eqList"] _ listDef
  let (B₃, _) ← l.val.install w₂ B₂ listDef ["eqList"]
  let test := fun i => B₃.check ⟨⟨0, cmp (.list .bool)⟩, []⟩ (.global (.method c.val i))
  let t ← test equal
  let u ← test unequal
  return (t.value w₃.model Fin.elim0 xs ys, u.value w₃.model Fin.elim0 xs ys)

end Silmaril.Logic.Lem.Classes.Examples
