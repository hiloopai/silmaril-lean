module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Cells

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec
namespace IRSB

/-- Non-nested structural key for decidable equality of raw expressions. -/
inductive Key where
  | const (w x : Nat)
  | get (o w : Nat)
  | tmp (i : Nat)
  | op (name : String) (args : Key)
  | load (e : Vex.Endian) (w : Nat) (a : Key)
  | ite (c x y : Key)
  | ccall (name : String) (w : Nat) (args : Key)
  | opaque (tag text : String)
  | nil
  | cons (x xs : Key)
  deriving DecidableEq

mutual
def key : Vex.Raw.Expr → Key
  | .const w x => .const w x
  | .get o w => .get o w
  | .tmp i => .tmp i
  | .op n xs => .op n (keys xs)
  | .load e w a => .load e w (key a)
  | .ite c x y => .ite (key c) (key x) (key y)
  | .ccall n w xs => .ccall n w (keys xs)
  | .opaque t x => .opaque t x

def keys : List Vex.Raw.Expr → Key
  | [] => .nil
  | x::xs => .cons (key x) (keys xs)
end

mutual
def unkey : Key → E
  | .const w x => .const w x
  | .get o w => .get o w
  | .tmp i => .tmp i
  | .op n xs => .op n (unkeys xs)
  | .load e w a => .load e w (unkey a)
  | .ite c x y => .ite (unkey c) (unkey x) (unkey y)
  | .ccall n w xs => .ccall n w (unkeys xs)
  | .opaque t x => .opaque t x
  | _ => .tmp 0

def unkeys : Key → List E
  | .cons x xs => unkey x :: unkeys xs
  | _ => []
end

mutual
theorem keyInv (x : Vex.Raw.Expr) : unkey (key x) = x := by
  cases x <;> simp only [key, unkey] <;> congr 1 <;> first | apply keyInv | apply keysInv

theorem keysInv (xs : List Vex.Raw.Expr) : unkeys (keys xs) = xs := by
  cases xs <;> simp only [keys, unkeys] <;> congr 1 <;> first | apply keyInv | apply keysInv
end

local instance : DecidableEq Vex.Raw.Expr := fun x y =>
  decidable_of_iff (key x = key y)
    ⟨fun h => by simpa only [keyInv] using congrArg unkey h, congrArg key⟩

deriving instance DecidableEq for Vex.Raw.Stmt
deriving instance DecidableEq for Vex.Raw.Block

attribute [-instance] instDecidableEqStmt instDecidableEqBlock
attribute [scoped instance] instDecidableEqBlock
