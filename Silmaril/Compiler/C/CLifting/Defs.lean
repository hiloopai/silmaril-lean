module

public import Silmaril.Compiler.C.Sem.C2.Defs
public import Silmaril.SSA.SimpleProfiles.Defs

/-! # Typed C2 lowerings for simple SQLite functions

New Silmaril applications of **Neel Krishnaswami**'s typed SSA. The
certificates inspect actual typed Ail and prepared tables. No certificate
takes execution or equivalence of the enclosing function as a premise. -/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting

open Cerberus Cerberus.Ail Compile.C Compile.C.Sem
open Silmaril.SSA.SimpleProfiles

/-- C2 returns a signed int to the caller after converting the expression. -/
structure Returns (fd : C1.FunDef) (e : TypedExpression) : Prop where
  ret : fd.ret = .int 4 true
  block : ∃ s, fd.body.node = .block [] [s] ∧ s.node = .return_ e

structure Literal (e : TypedExpression) (i : Int) : Prop where
  node : ∃ b, e.node = .const (.integer (.iconstant i b none))
  ty : typeOf e = .int 4 true

/-- Lower an argument-free function returning a signed integer literal. -/
structure Constant (P : C2.Prog) (g : Sym) where
  bits : BitVec 32
  fd : C1.FunDef
  e : TypedExpression
  lookup : P.funcs[g.number]? = some fd
  params : fd.params = []
  locals : fd.memLocals = []
  returns : Returns fd e
  literal : Literal e bits.toInt

def Constant.lower {P g} (c : Constant P g) : Tree scalar (BitVec 32) :=
  .done c.bits

/-- A by-value pointer parameter. No caller memory is used for the activation. -/
structure PointerArg (fd : C1.FunDef) (x : Sym) (objectType : Ctype) : Prop where
  params : fd.params = [(x.number, .ptr objectType)]
  locals : fd.memLocals = []
  register : fd.locals.contains x.number && !fd.inMem.contains x.number

structure PointerRead (x : Sym) (objectType : Ctype) (e : TypedExpression) : Prop where
  ty : typeOf e = .ptr objectType
  node : ∃ l, e.node = .rvalue l ∧ l.node = .ident x

structure Member (P : C2.Prog) (x : Sym) (objectType : Ctype)
    (e : TypedExpression) (off : Nat) (fieldType : Ctype) : Prop where
  node : ∃ p m, e.node = .memberofptr p m ∧ PointerRead x objectType p ∧
    P.member objectType m = .ok (off, fieldType)

/-- The condition and member base must read the same formal. Both the member
and the conditional expression have unsigned 32-bit type. -/
structure Getter (P : C2.Prog) (g : Sym) where
  offset : Nat
  fd : C1.FunDef
  x : Sym
  objectType : Ctype
  e : TypedExpression
  lookup : P.funcs[g.number]? = some fd
  arg : PointerArg fd x objectType
  returns : Returns fd e
  ty : typeOf e = .int 4 false
  select : ∃ p yes no field t, e.node = .cond p (some yes) no ∧
    PointerRead x objectType p ∧ yes.node = .rvalue field ∧
    Member P x objectType field offset t ∧ ofCtype t = .int 4 false ∧
    typeOf field = .int 4 false ∧ Literal no 0

def Getter.lower {P g} (c : Getter P g) (p : BitVec 64) : Tree memory (BitVec 32) :=
  if p = 0#64 then .done 0#32 else readField .i32 p c.offset

/-- Only the selected four bytes must agree. The null case imposes no
permissions or initializedness requirement. -/
def SameField (m : C1.Memory) (G : Grants) (h : Heap) (p : BitVec 64) (off : Nat) : Prop :=
  p ≠ 0#64 → Allowed G.reads .i32 p off ∧
    m.readBytes (p.toNat + off) 4 = .ok (bytes h (window .i32 p off)).toArray

/-- Register environment used by C2 for a single by-value argument. -/
def active (caller : C1.Env) (x : Sym) (p : BitVec 64) : C1.Env :=
  ⟨(∅ : Std.HashMap Nat Int).insert x.number p.toNat, ∅, caller.mem, caller.out⟩

end Silmaril.Compiler.C.CLifting
