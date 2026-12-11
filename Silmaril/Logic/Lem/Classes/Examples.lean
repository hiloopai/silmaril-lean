module

public import Silmaril.Logic.Lem.Classes.Link.Defs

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

/-- A flat namespace for the examples. All expression forms and local
shadowing are handled by the shared source resolver. -/
abbrev Globals (F : Fragment) := List (String × Elaboration.Entry (source F))

def expr (w : Elaboration.World) (globals : Globals w.frag) :
    Surface.Expr → Option (Inference.Expr (source w.frag) 0) :=
  let ns := Elaboration.Namespace.mk [] (globals.map fun (x, _) => (x, [x])) []
  let names : Link.Globals w.frag := fun key =>
    match key with | [x] => globals.lookup x | _ => none
  Link.resolve w names ns 32

def boolGlobals : Globals initial.frag :=
  [("equiv", ⟨_, .plain (.inr Prim.equiv)⟩), ("not", ⟨_, .plain (.inr Prim.neg)⟩)]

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
  let boolDef ← b.val.factory B (fun _ => expr initial boolGlobals)
  let w₁ := initial.extend ["eqBool"] _ boolDef
  let (B₁, _) ← b.val.install initial B boolDef ["eqBool"]
  let .value (.inline .all binding) := helper.val | none
  let (name, rhs) ← Elaboration.bindingRhs binding
  guard (name.val == "listEqual")
  let op ← Source.method? c .ocaml "="
  let helpers : Globals w₁.frag :=
    [("listEqualBy", ⟨_, .plain (.inl (.inr Prim.listEqualBy))⟩), ("=", ⟨_, .method c.val op⟩)]
  let ⟨q, defn⟩ ← B₁.infer (← expr w₁ helpers rhs)
  guard (q.needs.length == 1)
  let w₂ := w₁.extend ["listEqual"] _ defn
  let B₂ : Backend w₂.frag := B₁.map Hom.left
  let sym ← Link.qualified? w₂ ["listEqual"] q
  let globals : Globals w₂.frag :=
    [("listEqual", ⟨_, .qualified q sym.val⟩), ("not", ⟨_, .plain (.inl (.inl (.inr Prim.neg)))⟩)]
  let listDef ← l.val.factory B₂ (fun _ => expr w₂ globals)
  let w₃ := w₂.extend ["eqList"] _ listDef
  let (B₃, _) ← l.val.install w₂ B₂ listDef ["eqList"]
  let test := fun i => B₃.check ⟨⟨0, cmp (.list .bool)⟩, []⟩ (.global (.method c.val i))
  let t ← test equal
  let u ← test unequal
  return (t.value w₃.model Fin.elim0 xs ys, u.value w₃.model Fin.elim0 xs ys)


/-! ## MapKeyType from SetType

The designated model interprets the nominal ordering type and boolCompare.
Lem's conditional default then produces a map key comparator without a
separate MapKeyType instance for bool.
-/

def ordering : TypeCtor := ⟨["Basic_classes"], "ordering", 0, 0⟩
def orderTy : Ty 0 := .named ordering Fin.elim0 Fin.elim0
def compareScheme : Core.Scheme := ⟨0, .arr .bool (.arr .bool orderTy)⟩

@[instance_reducible] def orderingTypes : TypeModel :=
  TypeModel.unit.bind ordering (fun _ _ => ⟨Ordering, Ordering.eq⟩)

def compareModel : @Model orderingTypes (Elaboration.single compareScheme)
  | _, .fresh, _ => fun (x y : Bool) => compare x y

/-- Only the designated runtime assumes a representation of ordering.
The abstract model has no constructors at arbitrary named carriers. -/
def ordered : Elaboration.World where
  frag := Elaboration.World.initial.frag.sum (Elaboration.single compareScheme)
  data := Elaboration.World.initial.data.comp Hom.left
  lists := Elaboration.World.initial.lists.comp Hom.left
  lookup k := if k = ["Basic_classes", "boolCompare"] then some ⟨_, .inr .fresh⟩ else none
  model := fun [_] => Elaboration.World.initial.model.sum (fun s _ δ => (s.body.denote δ).point)
  types := orderingTypes
  runtime := @Model.sum orderingTypes _ _ (@Elaboration.World.initial.model orderingTypes) compareModel

def runCompare (setCls boolInst mapCls mapDefault : Surface.Decl) (x y : Bool) : Option Ordering := do
  let ns : Elaboration.Namespace := .table [] [] [] { types := [("ordering", ordering)] }
  let s ← (Source.readClassIn ns 16 ["Basic_classes"] setCls).toOption
  let m ← (Source.readClassIn ns 16 ["Map"] mapCls).toOption
  let cmpSet ← Source.method? s .ocaml "setElemCompare"
  let cmpKey ← Source.method? m .ocaml "mapKeyCompare"
  let lookup : Source.Lookup := fun p => match Elaboration.components p with
    | ["SetType"] => some s.val
    | ["MapKeyType"] => some m.val
    | _ => none
  let b ← (Source.readInstanceIn ns lookup 16 boolInst).toOption
  let d ← (Source.readInstanceIn ns lookup 16 mapDefault).toOption
  let B : Backend ordered.frag := ⟨ordered.data, [], 8⟩
  let ⟨_, prim⟩ ← ordered.lookup ["Basic_classes", "boolCompare"]
  let t ← b.val.factory B (fun _ => expr ordered [("boolCompare", ⟨_, .plain prim⟩)])
  let w₁ := ordered.extend ["setBool"] _ t
  let (B₁, _) ← b.val.install ordered B t ["setBool"]
  let u ← d.val.factory B₁ (fun _ => expr w₁ [("setElemCompare", ⟨_, .method s.val cmpSet⟩)])
  let w₂ := w₁.extend ["mapDefault"] _ u
  let (B₂, _) ← d.val.install w₁ B₁ u ["mapDefault"]
  let app ← B₂.check ⟨compareScheme, []⟩ (.global (.method m.val cmpKey))
  return (@Term.value _ w₂.types _ _ w₂.runtime app Fin.elim0) x y

end Silmaril.Logic.Lem.Classes.Examples
