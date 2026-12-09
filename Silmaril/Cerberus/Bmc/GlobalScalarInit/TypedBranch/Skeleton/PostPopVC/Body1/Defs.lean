module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Defs

/-! Typed frontier for the observed body VC 1 and restored equality 172.
Only the PNVI tag and provenance are interpreted. Addresses are opaque. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1

open Silmaril.Logic.Smt

structure Join where
  vcSlot : Nat
  vcRoot : Nat
  nullTest : Nat
  selector : Nat
  bound : Int
  bindingSlot : Nat
  bindingRoot : Nat
  lhs : Nat
  field : Int
  address : Nat

def decodeForm (form : SE) : Option Join := do
  let .list [.atom "body-vc1-v1",
    .list [.atom "vc", i, r, .list [.atom "and",
      .list [.atom "not", .list [.atom "is-null", x]],
      .list [.atom "not", .list [.atom "le", .list [.atom "provenance", y], .atom k]]]],
    .list [.atom "binding", j, q, .list [.atom "eq", .list [.atom "pnvi", l],
      .list [.atom "allocated", .atom p, .list [.atom "address", a]]]]] := form | none
  return ⟨← nat i, ← nat r, ← nat x, ← nat y, ← k.toInt?, ← nat j, ← nat q,
    ← nat l, ← p.toInt?, ← nat a⟩

def decode (input : String) : Option (Capture × Join) := do
  if input.utf8ByteSize > 64 * 1024 then none else
    let some [s,j] := readForms input.toUTF8.data.toList | none
    return (← PostPopVC.decodeForm s, ← decodeForm j)

def check (c : Capture) (j : Join) : Bool :=
  PostPopVC.check c && j.vcSlot == 1 && j.bindingSlot == 172 &&
  c.body[j.vcSlot]? == some j.vcRoot && c.postPop[j.bindingSlot]? == some j.bindingRoot &&
  j.vcRoot != j.bindingRoot && decide (j.nullTest = j.lhs ∧ j.selector = j.lhs ∧ j.bound < j.field)

inductive Pointer (Addr : Type) where
  | allocated (prov : Int) (address : Addr)
  | null
  | fn

variable {Addr : Type}

def Pointer.isNull : Pointer Addr → Bool
  | .null => true
  | _ => false

/-- `get_prov` projects the integer field of the allocated constructor. A
selector on another constructor is unspecified; `off` interprets that case. -/
def Pointer.provenance (off : Pointer Addr → Int) : Pointer Addr → Int
  | .allocated p _ => p
  | x => off x

/-- Total `get_addr`: an allocated pointer supplies its address, while a
nonmatching constructor uses the same model's off-constructor address. -/
def Pointer.address (off : Pointer Addr → Addr) : Pointer Addr → Addr
  | .allocated _ a => a
  | p => off p

def positive (j : Join) (v : Nat → Pointer Addr) (off : Pointer Addr → Int) : Bool :=
  !(v j.nullTest).isNull && !decide ((v j.selector).provenance off ≤ j.bound)

def binding (j : Join) (v : Nat → Pointer Addr) (a : Nat → Addr) : Prop :=
  v j.lhs = .allocated j.field (a j.address)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1
