module

public import Silmaril.Wasm.Validation.Intrinsic.Numeric.Defs
public import Silmaril.Wasm.Binaryen.Intrinsic.Defs

/-! A numeric WAX construction fragment. Every expression has an ordered result vector.
Arguments are single-valued and an if has one inline result. Calls can return any vector.
This module constructs Core terms directly, without lowering or reifying raw syntax. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Scoped

open Validation Validation.Intrinsic.Numeric
open Binaryen.Intrinsic (thenPlain keepValue)

mutual

inductive Expr : Context → List Wasm.NumType → Type where
  | get {C t} (r : Local C t) : Expr C [t]
  | call {C} (s : Signature) (r : Intrinsic.Ref .func C.funcs s.closed)
      (args : Args C s.params) : Expr C s.results
  | ite {C t} (cond : Expr C [.int .i32])
      (yes no : Expr (C.withLabel [.num t]) [t]) : Expr C [t]

inductive Args : Context → List Wasm.NumType → Type where
  | nil {C} : Args C []
  | cons {C t ts} (head : Expr C [t]) (tail : Args C ts) : Args C (t :: ts)

end

mutual

def Expr.compile {C ts} : Expr C ts → Code C [] (stack ts)
  | .get r => .single (.localGet r)
  | .call s r args => thenPlain args.compile (.single (.call (s.callee r)))
  | .ite (t := t) cond yes no =>
    thenPlain cond.compile (.single (.if_ (.value (.num t)) (.value (.num t)) yes.compile no.compile))

def Args.compile {C ts} : Args C ts → Code C [] (stack ts)
  | .nil => .nil
  | .cons a rest => thenPlain a.compile (keepValue (.num _) rest.compile)

end

/-- Local declarations belong to the function. Writes precede the final expression. -/
inductive Body (C : Context) (results : List Wasm.NumType) where
  | result (e : Expr C results)
  | set {t} (r : Local C t) (e : Expr C [t]) (rest : Body C results)

def Body.compile {C ts} : Body C ts → Code C [] (stack ts)
  | .result e => e.compile
  | .set r e rest => thenPlain (thenPlain e.compile (write r)) rest.compile

structure Function (h : Header) (d : Slot h.table) where
  locals : List Wasm.NumType
  body : Body (d.sig.scope h.context locals) d.sig.results

inductive Functions (h : Header) : List (Slot h.table) → Type where
  | nil : Functions h []
  | cons {d ds} (head : Function h d) (tail : Functions h ds) : Functions h (d :: ds)

def Functions.compile {h ds} : Functions h ds → Intrinsic.Functions h.context (assigned ds)
  | .nil => .nil
  | .cons (d := d) f fs => .cons (h.function d f.locals f.body.compile) fs.compile

/-- Parts can be built separately in the same final index space. -/
def Functions.append {h ds es} (left : Functions h ds) (right : Functions h es) :
    Functions h (ds ++ es) :=
  match left with
  | .nil => right
  | .cons f fs => .cons f (fs.append right)

structure Module (h : Header) where
  ready : Ready h
  funcs : Functions h h.defs

def Module.compile {h} (m : Module h) : Intrinsic.Module h.interface :=
  h.finish m.ready m.funcs.compile

end Silmaril.Wasm.Wax.Full.Scoped
