module

public import Silmaril.SSA.SimpleProfiles.Defs
public import Silmaril.SSA.SQLite.CallsABI.Fragment
public import Silmaril.SSA.MLIR.Arith.Defs

/-! # Acyclic scalar, memory and helper-call profiles of Neel Krishnaswami's λ_iter

A body is an intrinsically typed `SSA.Tm`. The additional check excludes
iteration. Its denotation is a tree of requests from exactly one dialect.
-/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI hiding Ty pthreadMutexEnter
open SQLite.CallsABI renaming Ty → Scalar

abbrev Code := _root_.SSA.Ty Scalar

def unpackRet : (t : Option Scalar) → Value (retTy t) → Result t
  | none, _ => ()
  | some _, v => v

/-- Modular arithmetic has no poison or overflow flags. Pointer identity is
tested separately. A literal pointer requires independent provenance at a lift. -/
inductive PureOp where
  | lit (t : Scalar) (v : t.Val)
  | binary (t : Scalar) (integer : t ≠ .ptr) (op : MLIR.Arith.BinOp)
  | isNull

def PureOp.src : PureOp → Code
  | .lit .. => .unit
  | .binary t .. => .prod (.base t) (.base t)
  | .isNull => .base .ptr

def PureOp.trg : PureOp → Code
  | .lit t _ | .binary t .. => .base t
  | .isNull => .sum .unit .unit

def PureOp.eval : (op : PureOp) → Value op.src → Value op.trg
  | .lit _ v, _ => v
  | .binary _ _ op, (x, y) => op.denote x y
  | .isNull, p => if (show BitVec 64 from p) = 0#64 then Sum.inl () else Sum.inr ()

def Dialect.ssa (d : Dialect) : _root_.SSA.Sig where
  Base := Scalar
  POp := PureOp
  EOp := d.Op
  psrc := PureOp.src
  ptrg := PureOp.trg
  esrc op := argTy (d.sig op).params
  etrg op := retTy (d.sig op).result

variable {d : Dialect} {ε : _root_.SSA.Eff}

def lookup {Γ : List Code} {a : Code} : _root_.SSA.Var (S := d.ssa) Γ a → Locals Γ → Value a
  | .z, (v, _) => v
  | .s x, (_, vs) => lookup x vs

/-- Evaluate only finite, acyclic terms, including the untaken arms of cases
in the syntactic check. -/
def acyclic {ε : _root_.SSA.Eff} {s : _root_.SSA.Sig} {γ : _root_.SSA.Ctx s} {t : s.Ty} :
    _root_.SSA.Tm s ε γ t → Prop
  | .var _ | .unit => True
  | .pop _ x | .eop _ x | .inl x | .inr x | .abort x => acyclic x
  | .let_ x y | .letpair x y | .pair x y => acyclic x ∧ acyclic y
  | .case x l r => acyclic x ∧ acyclic l ∧ acyclic r
  | .iter .. => False

/-- Left-to-right evaluation with newest SSA binder first. -/
def denote {ε : _root_.SSA.Eff} {Γ : List Code} {a : Code} :
    (t : _root_.SSA.Tm d.ssa ε Γ a) → acyclic t → Locals Γ → Tree d (Value a)
  | .var x, _, vs => .done (lookup x vs)
  | .unit, _, _ => .done ()
  | .pop op x, h, vs => (denote x h vs).bind fun v => .done (PureOp.eval op v)
  | .eop op x, h, vs => (denote x h vs).bind fun v =>
      .ask op (arguments (d.sig op).params v) (fun r => .done (reply (d.sig op).result r))
  | .let_ x y, h, vs => (denote x h.1 vs).bind fun v => denote y h.2 (v, vs)
  | .pair x y, h, vs => (denote x h.1 vs).bind fun u =>
      (denote y h.2 vs).bind fun v => .done (u, v)
  | .letpair x y, h, vs => (denote x h.1 vs).bind fun (u, v) => denote y h.2 (v, u, vs)
  | .inl x, h, vs => (denote x h vs).bind fun v => .done (Sum.inl v)
  | .inr x, h, vs => (denote x h vs).bind fun v => .done (Sum.inr v)
  | .case x l r, h, vs => (denote x h.1 vs).bind fun
      | .inl u => denote l h.2.1 (u, vs)
      | .inr v => denote r h.2.2 (v, vs)
  | .abort x, h, vs => (denote x h vs).bind Empty.elim
  | .iter .., h, _ => False.elim h

def inputs : (ts : List Scalar) → Vals ts → Locals (ts.map .base)
  | [], _ => ()
  | _ :: ts, (a, tail) => (a, inputs ts tail)

/-- Prototype order at entry. Local names are de Bruijn binders. -/
structure Body (d : Dialect) (ε : _root_.SSA.Eff) (s : Sig) where
  term : _root_.SSA.Tm d.ssa ε (s.params.map .base) (retTy s.result)
  finite : acyclic term

def Body.tree {s : Sig} (f : Body d ε s) (args : s.Args) : Tree d s.Ret :=
  (denote f.term f.finite (inputs s.params args)).bind fun v => .done (unpackRet s.result v)

/-- Scalar instructions shared by every body profile. -/
def literal {Γ : List Code} (t : Scalar) (v : t.Val) :
    _root_.SSA.Tm d.ssa ε Γ (.base t) :=
  .pop (S := d.ssa) (PureOp.lit t v) .unit

def binary {Γ : List Code} {t : Scalar} (integer : t ≠ .ptr) (op : MLIR.Arith.BinOp)
    (x y : _root_.SSA.Tm d.ssa ε Γ (.base t)) : _root_.SSA.Tm d.ssa ε Γ (.base t) :=
  .pop (S := d.ssa) (PureOp.binary t integer op) (.pair x y)

/-- Shorthand for two common instruction forms on already-bound operands. -/
abbrev Local (Γ : List Code) (t : Scalar) := _root_.SSA.Var (S := memory.ssa) Γ (.base t)

def loadAt {Γ : List Code} (t : Scalar) (p : Local Γ .ptr) (off : Nat) :
    _root_.SSA.Tm memory.ssa .imp Γ (.base t) :=
  .eop (S := memory.ssa) (Access.load t off) (.pair (.var p) .unit)

def storeAt {Γ : List Code} {t : Scalar} (p : Local Γ .ptr) (off : Nat) (v : Local Γ t) :
    _root_.SSA.Tm memory.ssa .imp Γ .unit :=
  .eop (S := memory.ssa) (Access.store t off) (.pair (.var p) (.pair (.var v) .unit))

end Silmaril.SSA.SimpleProfiles
