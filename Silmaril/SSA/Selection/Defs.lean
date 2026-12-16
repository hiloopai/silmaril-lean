module

public import Lean.Data.Json
public import Silmaril.SSA.ControlFlow.Defs

/-! Register and block boundaries for instruction selection.
Uses the library's SSA control-flow driver. See the instruction selection guide
for the relation to Neel Krishnaswami's SSA work and the two compiler profiles. -/

@[expose] public section
namespace Silmaril.SSA.Selection

open Lean (Json ToJson FromJson toJson fromJson?)

abbrev Word := BitVec 32
abbrev Regs := Nat → Word

/-- Pseudo-registers are disjoint whole words. -/
def write (s : Regs) (dst : Nat) (v : Word) : Regs :=
  fun r => if r = dst then v else s r

/-- Constant operands use unsigned decimal notation in records. -/
structure Literal where
  bits : Word
  deriving Repr, DecidableEq

instance : ToJson Literal := ⟨fun k => toJson k.bits.toNat⟩
instance : FromJson Literal where
  fromJson? j := do
    let n ← j.getNat?
    if n < 2 ^ 32 then return ⟨BitVec.ofNat 32 n⟩
    else throw "literal outside the unsigned 32-bit range"

inductive Exit where
  | jump (label : Nat)
  | branchZero (reg ifZero ifNonzero : Nat)
  | ret (reg : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

def Exit.targets : Exit → List Nat
  | .jump l => [l]
  | .branchZero _ z nz => [z, nz]
  | .ret _ => []

/-- Tests and returns read the post-block registers. -/
def Exit.take (s : Regs) : Exit → (Nat × Regs) ⊕ Word
  | .jump l => .inl (l, s)
  | .branchZero r z nz => .inl (if s r = 0 then z else nz, s)
  | .ret r => .inr (s r)

structure Block (B : Type) where
  body : B
  exit : Exit
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Zero-based block labels, with entry at zero. Back edges are allowed. -/
abbrev CFG (B : Type) := List (Block B)

variable {B C : Type}

def CFG.lower (f : B → C) (g : CFG B) : CFG C :=
  g.map fun b => ⟨f b.body, b.exit⟩

/-- A missing label or a rejected body has no successor. -/
def CFG.driver (eval : B → Regs → Option Regs) (g : CFG B) :
    ControlFlow.Driver (Nat × Regs) Word Nat Unit where
  label := Prod.fst
  exit _ := ()
  next p := do
    let b ← g[p.1]?
    let s ← eval b.body p.2
    return b.exit.take s

/-- Check every body and both arms of every branch, even in unreachable blocks. -/
def CFG.valid (check : B → Bool) (g : CFG B) : Bool :=
  !g.isEmpty && g.all fun b => check b.body && b.exit.targets.all (· < g.length)

/-- Versioned Silmaril record format for a specific IR and word type. -/
structure Profile (B : Type) where
  format : String
  check : B → Bool

def Profile.encode [ToJson B] (p : Profile B) (g : CFG B) : Json :=
  Json.mkObj [("format", toJson p.format), ("blocks", toJson g)]

/-- Re-encoding rejects extra fields, ambiguous tags and foreign profiles.
The boundary is a JSON value with unique keys. -/
def Profile.decode [ToJson B] [FromJson B] (p : Profile B) (j : Json) :
    Except String (CFG B) :=
  match (j.getObjVal? "blocks").bind fromJson? with
  | .error msg => .error msg
  | .ok g =>
    if !(p.encode g == j) then .error "unexpected fields or format"
    else if CFG.valid p.check g then .ok g
    else .error "invalid block, dependency or label"

end Silmaril.SSA.Selection
