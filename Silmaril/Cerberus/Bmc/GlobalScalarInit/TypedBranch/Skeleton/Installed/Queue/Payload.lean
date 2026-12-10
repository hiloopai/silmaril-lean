module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Thms

/-! The loaded-value fragment of the pinned printer. Arrays here are
constant arrays with finitely many stores, interpreted over all integers.
See bmc_sorts.ml at the capture pin, lines 60–183, 832–879 and 1215–1244. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue
open SameLoc PostPopVC.Body1

inductive IntBase where
  | ichar | short | int | long | longLong | intptr
  deriving DecidableEq

inductive IntType where
  | char | bool | signed (b : IntBase) | unsigned (b : IntBase) | size | ptrdiff
  deriving DecidableEq

inductive Basic where
  | integer (t : IntType)
  deriving DecidableEq

inductive CType where
  | void | basic (b : Basic) | ptr (t : CType) | array (n : Int) | structType (id : Int)
  | atomic (t : CType)
  deriving DecidableEq

def signedInt := CType.basic (.integer (.signed .int))

inductive Loaded (α : Type) where
  | specified (v : α)
  | unspecified (t : CType)
  deriving DecidableEq

def Loaded.spec {α : Type} : Loaded α → Bool
  | .specified _ => true
  | .unspecified _ => false

def Loaded.payload {α : Type} (off : α) : Loaded α → α
  | .specified v => v
  | .unspecified _ => off

def Loaded.ctype {α : Type} : Loaded α → CType
  | .specified _ => signedInt
  | .unspecified t => t

local instance : DecidableEq (Pointer Address) := fun p q => by
  cases p <;> cases q <;> simp <;> infer_instance

inductive Base where
  | integer (v : Loaded Int)
  | pointer (v : Loaded (Pointer Address))
  deriving DecidableEq

def Base.isInt : Base → Bool
  | .integer _ => true
  | .pointer _ => false

def Base.getInt : Base → Loaded Int
  | .integer i => i
  | .pointer _ => .specified 0

def Base.getPtr : Base → Loaded (Pointer Address)
  | .integer _ => .specified .null
  | .pointer p => p

structure Cells where
  fallback : Base
  writes : List (Int × Base)

def Cells.const (v : Base) : Cells := ⟨v,[]⟩
def Cells.store (a : Cells) (i : Int) (v : Base) := {a with writes := (i,v) :: a.writes}
def Cells.select (a : Cells) (i : Int) := (a.writes.lookup i).getD a.fallback

/-- Compare the common tail outside both supports and every touched
index, including indices overwritten by subsequent stores. -/
def Cells.equal (a b : Cells) : Bool :=
  decide (a.fallback = b.fallback) &&
  (a.writes ++ b.writes).all fun p => decide (a.select p.1 = b.select p.1)

def zeroArray := Cells.const (.integer (.specified 0))

inductive Payload where
  | base (v : Base)
  | array (v : Loaded Cells)

def Payload.isBase : Payload → Bool
  | .base _ => true
  | .array _ => false

def Payload.getBase : Payload → Base
  | .base v => v
  | .array _ => .integer (.specified 0)

def Payload.getArray : Payload → Loaded Cells
  | .base _ => .specified zeroArray
  | .array v => v

def arrayEqual : Loaded Cells → Loaded Cells → Bool
  | .specified a, .specified b => a.equal b
  | .unspecified a, .unspecified b => decide (a = b)
  | _, _ => false

def Payload.equal : Payload → Payload → Bool
  | .base a, .base b => decide (a = b)
  | .array a, .array b => arrayEqual a b
  | _, _ => false

def arrayMeaning : Loaded Cells → Loaded (Int → Base)
  | .specified a => .specified a.select
  | .unspecified t => .unspecified t

def Payload.meaning : Payload → Sum Base (Loaded (Int → Base))
  | .base b => .inl b
  | .array a => .inr (arrayMeaning a)

def intMod (x y : Int) := if y = 0 then 0 else x % y

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue
