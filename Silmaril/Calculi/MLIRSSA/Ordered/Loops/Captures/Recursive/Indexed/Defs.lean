module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Thms
public import Silmaril.SSA.MLIR.Institution.Thms

/-! # Express nested control as genuine isolated MLIR region applications -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed

open Silmaril.MLIR
open Institution (Profile OpArity Term Equation)

/-- Input packets, computations and their possible observations.
These are semantic sorts of the generated equational signature. -/
inductive Ty where
  | input (Γ : Ctx)
  | computation (k : Kind)
  | observations (R : Ctx)

abbrev Shape := Ctx × Kind

abbrev single (t : Ty) : Fin 1 → Ty := fun _ => t

abbrev arity (rs : List Shape) : OpArity true :=
  ⟨1, 1, ⟨rs.length, fun _ => ⟨1, 1⟩⟩⟩

def profile (a b : Ty) (rs : List Shape) : Profile (arity rs) Ty where
  operand := single a
  result := single b
  param i := single (.input (rs.get i).1)
  yield i := single (.computation (rs.get i).2)

/-- A symbol only carries local wiring or one scalar opcode. All
subprograms reside in actual region slots, including continuations. -/
inductive Symbol (O : Pure.OpSignature) : {a : OpArity true} → Profile a Ty → Type where
  | finish {Γ} (k : Kind) (t : k.Term Γ) : Symbol O (profile (.input Γ) (.computation k) [])
  | call {Γ A w} (op : O A w) (xs : Pure.Operands Γ A) (k : Kind) :
      Symbol O (profile (.input Γ) (.computation k) [(w :: Γ, k)])
  | branch {Γ} (test : Arith.Var Γ Pure.i1) (J : Ctx) (k : Kind) :
      Symbol O (profile (.input Γ) (.computation k) [(Γ, .yield J), (Γ, .yield J), (J ++ Γ, k)])
  | loop (Γ S C P : Ctx) (k : Kind) :
      Symbol O (profile (.input Γ) (.computation k) [(Γ, .enter S C),
        (scope S C Γ, .condition P), (scope P C Γ, .yield S), (scope P C Γ, k)])
  | observe (R : Ctx) : Symbol O (profile (.computation (.yield R)) (.observations R) [])

abbrev signature (O : Pure.OpSignature) : Institution.Signature true := ⟨Ty, Symbol O⟩

abbrev Body (O : Pure.OpSignature) (s : Shape) :=
  Term (signature O) (single (.input s.1)) (.computation s.2)

variable {O : Pure.OpSignature} {Γ R : Ctx} {k : Kind} {rs : List Shape}

abbrev Children (O : Pure.OpSignature) (rs : List Shape) :=
  (i : Fin rs.length) → Body O (rs.get i)

def Children.nil : Children O [] := fun i => i.elim0

def Children.cons {a : Shape} (x : Body O a) (xs : Children O rs) : Children O (a :: rs) :=
  Fin.cases x xs

/-- The only free variable of each body is its own parameter. -/
def node (f : Symbol O (profile (.input Γ) (.computation k) rs)) (children : Children O rs) :
    Body O (Γ, k) :=
  Term.app (S := signature O) f (fun _ => .var 0) (fun i _ => children i) 0

def quote : {Γ : Ctx} → {k : Kind} → Block O Γ k → Body O (Γ, k)
  | _, k, .done t => node (.finish k t) .nil
  | _, k, .letOp op xs next => node (.call op xs k) (.cons (quote next) .nil)
  | _, k, .letIf (J := J) t a b c =>
      node (.branch t J k) (.cons (quote a) (.cons (quote b) (.cons (quote c) .nil)))
  | Γ, k, .letWhile (S := S) (C := C) (P := P) a t b c =>
      node (.loop Γ S C P k) (.cons (quote a) (.cons (quote t) (.cons (quote b) (.cons (quote c) .nil))))

def observe (c : Block O Γ (.yield R)) : Term (signature O) (single (.input Γ)) (.observations R) :=
  Term.app (S := signature O) (Symbol.observe R) (fun _ => quote c) (fun i => i.elim0) 0

/-- Equality of possible observations, universally quantified over
the input packet (SSA values and initial store). -/
def equation (c d : Block O Γ (.yield R)) : Equation (signature O) :=
  ⟨1, 1, single (.input Γ), single (.observations R), fun _ => observe c, fun _ => observe d⟩

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed
