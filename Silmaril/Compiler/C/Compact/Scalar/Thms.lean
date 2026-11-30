module

public import Silmaril.Compiler.C.Compact.Scalar.Defs
import Silmaril.Compiler.C.Flow.Thms
import Silmaril.Proofs.Compiler.C.CompactScalar.Flow
import Silmaril.Proofs.Compiler.C.CompactScalar.Integer
import Silmaril.Proofs.Compiler.C.CompactScalar.Typed

public section
namespace Silmaril.Compiler.C.Compact.Scalar

open Silmaril.Compile.C Silmaril.Compile.C.Sem Silmaril.Cerberus

theorem cast_eq_c0 (ty : IntType) (value : Int) (accepted : ty.castDefined value = true) :
    ty.cast value = C0.convTo (ofIntegerType ty.cInteger) value :=
  Proofs.Compiler.C.CompactScalar.cast_eq_c0 ty value accepted

theorem cast_inRange {ty : IntType} {value : Int} (valid : ty.inRange value = true) :
    ty.cast value = .ok value :=
  Proofs.Compiler.C.CompactScalar.cast_inRange valid

theorem cast_unsigned {ty : IntType} (unsigned : ty.signed = false) (value : Int) :
    ty.cast value = .ok (value % (2 ^ (8 * ty.bytes) : Int)) :=
  Proofs.Compiler.C.CompactScalar.cast_unsigned unsigned value

theorem cast_signed_rejected {ty : IntType} (signed : ty.signed = true) {value : Int}
    (outside : ty.inRange value = false) :
    ty.cast value = .error (.unsupported "compact scalar signed cast outside destination range") :=
  Proofs.Compiler.C.CompactScalar.cast_signed_rejected signed outside

theorem defined_cast (read : Nat → Option Int) (destination : IntType) (operand : ErasedExpr) :
    (ErasedExpr.cast destination operand).defined read ↔
      ∃ value, operand.eval read = .ok value ∧ destination.castDefined value = true :=
  Proofs.Compiler.C.CompactScalar.defined_cast read destination operand

theorem eval_inRange (read : Nat → Option Int) (expr : ErasedExpr) {value : Int}
    (evaluated : expr.eval read = .ok value) : expr.type.inRange value = true :=
  Proofs.Compiler.C.CompactScalar.eval_inRange read expr evaluated

theorem Expr.eval_inRange {scope : List IntType} {ty : IntType} (env : Env scope)
    (expr : Expr scope ty) {value : Int} (evaluated : expr.eval env = .ok value) :
    ty.inRange value = true :=
  Proofs.Compiler.C.CompactScalar.typed_eval_inRange env expr evaluated

theorem Expr.defined_cast {scope : List IntType} {source : IntType} (env : Env scope)
    (destination : IntType) (operand : Expr scope source) :
    (Expr.cast destination operand).defined env ↔
      ∃ value, operand.eval env = .ok value ∧ destination.castDefined value = true :=
  Proofs.Compiler.C.CompactScalar.typed_defined_cast env destination operand

theorem Expr.erase_type {scope : List IntType} {ty : IntType} (expr : Expr scope ty) :
    expr.erase.type = ty :=
  Proofs.Compiler.C.CompactScalar.erase_type expr

theorem Expr.erase_scoped {scope : List IntType} {ty : IntType} (expr : Expr scope ty) :
    expr.erase.scoped scope = true :=
  Proofs.Compiler.C.CompactScalar.erase_scoped expr

theorem Expr.eval_erase {scope : List IntType} {ty : IntType} (expr : Expr scope ty)
    (read : Nat → Option Int) :
    expr.erase.eval read = expr.eval (Env.ofRead read) :=
  Proofs.Compiler.C.CompactScalar.eval_erase expr read

/-- Renaming transports the full outcome, including missing reads and cast refusals. -/
theorem Expr.eval_rename {source target : List IntType} {ty : IntType}
    (rename : Renaming source target) (env : Env target) (expr : Expr source ty) :
    (expr.rename rename).eval env = expr.eval (Env.project rename env) :=
  Proofs.Compiler.C.CompactScalar.eval_rename rename env expr

theorem Expr.defined_rename {source target : List IntType} {ty : IntType}
    (rename : Renaming source target) (env : Env target) (expr : Expr source ty) :
    (expr.rename rename).defined env ↔ expr.defined (Env.project rename env) := by
  simp only [Expr.defined, Expr.eval_rename]

/-- Flow can evaluate an erased typed fill against the same initialized slots. -/
theorem Expr.eval_flow (entry : State) {ty : IntType} (expr : Expr entry.scope ty)
    (slots : entry.scope.length ≤ slotLimit) (depth : expr.erase.depth ≤ expressionLimit) :
    semantics.eval expr.erase entry =
      (expr.eval entry.env).map (fun value => (⟨ty, value⟩, entry)) :=
  Proofs.Compiler.C.CompactScalar.eval_flow entry expr slots depth

theorem admit_sound {scope : List IntType} {expected : IntType} {expr : ErasedExpr}
    {typed : Expr scope expected} (admitted : expr.admit scope expected = .ok typed) :
    typed.erase = expr ∧ expr.scoped scope = true :=
  Proofs.Compiler.C.CompactScalar.admit_sound admitted

theorem eval_result {expr : ErasedExpr} {entry updated : State} {value : Value}
    (evaluated : semantics.eval expr entry = .ok (value, updated)) :
    expr.eval entry.read = .ok value.integer ∧ value.type = expr.type ∧ updated = entry :=
  Proofs.Compiler.C.CompactScalar.eval_result evaluated

theorem semantics_agrees : Flow.Semantics.Agrees semantics semantics Eq ErasedExpr.Rel Eq Eq Eq :=
  Proofs.Compiler.C.CompactScalar.semantics_agrees

/-- Same-type cast replacement lifts through matched declarations and
statements, preserving the typed return, state, fallthrough and exact stop. -/
theorem body_run_agrees {lhs rhs : Flow.Body Decl ErasedExpr}
    (decls : Flow.Decls.Rel Eq ErasedExpr.Rel lhs.decls rhs.decls)
    (code : Flow.Stmt.Rel Eq ErasedExpr.Rel lhs.code rhs.code) :
    Flow.Step.Agrees Eq Eq (Flow.Control.Rel Eq) (lhs.run semantics) (rhs.run semantics) :=
  Flow.Body.run_agrees decls code semantics_agrees

/-- Successful scalar evaluation agrees with C0 on the canonical Ail
expression. The corresponding reads, including object identities in the
activation, are supplied by the caller. -/
theorem eval_toAil (read : Nat → Option Int) (symbol : Nat → Sym)
    (program : C0.Prog) (fn : C0.FunDef) (env : C0.Env)
    (readAgrees : ∀ index value, read index = some value → C0.readVar fn env (symbol index) = .ok value)
    (expr : ErasedExpr) (fuel : Nat) (enough : expr.depth ≤ fuel) {value : Int}
    (evaluated : expr.eval read = .ok value) :
    C0.evalE program fuel fn (expr.toAil symbol) env = .ok (value, env) :=
  Proofs.Compiler.C.CompactScalar.eval_toAil read symbol program fn env readAgrees
    expr fuel enough evaluated

/-- Signed-`int` entry point for the canonical Ail bridge. `ErasedExpr.asSignedInt`
supplies the typed expression after checking its lexical scope and result type. -/
theorem Expr.eval_toAil {scope : List IntType} (expr : Expr scope .int)
    (read : Nat → Option Int) (symbol : Nat → Sym)
    (program : C0.Prog) (fn : C0.FunDef) (env : C0.Env)
    (readAgrees : ∀ index value, read index = some value → C0.readVar fn env (symbol index) = .ok value)
    (fuel : Nat) (enough : expr.erase.depth ≤ fuel) {value : Int}
    (evaluated : expr.eval (Env.ofRead read) = .ok value) :
    C0.evalE program fuel fn (expr.erase.toAil symbol) env = .ok (value, env) :=
  Scalar.eval_toAil read symbol program fn env readAgrees expr.erase fuel enough
    ((expr.eval_erase read).trans evaluated)

end Silmaril.Compiler.C.Compact.Scalar
