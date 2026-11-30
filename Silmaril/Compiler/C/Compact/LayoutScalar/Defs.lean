module

public import Silmaril.Compiler.C.Compact.Layout.Defs
public import Silmaril.Compiler.C.Compact.Scalar.Defs

/-! A signed-int member read followed by an admitted scalar expression over one private slot. -/

@[expose] public section
namespace Silmaril.Compiler.C.Compact.LayoutScalar

open Silmaril.Compiler.C
open Silmaril.Compile.C.Sem

abbrev Stop := Sum Layout.Stop C0.Stop

/-- The field view carries the initialized scalar activation alongside the layout projection. -/
structure ProjectedState where
  field : Layout.FieldState
  locals : Scalar.State

def scalarEntry (n : Int) : Scalar.State := #[⟨.int, n⟩]

def scalarRead (n : Int) (slot : Nat) : Option Int := if slot = 0 then some n else none

/-- The caller supplies the byte base of the live object. The layout model uses object IDs
for lookup. The projection retains the ID, nominal tag, schema, member and layout locals. -/
structure EntryRel (view : Layout.Projection) (base : Nat) (n : Int)
    (src : Layout.State) (dst : ProjectedState) : Prop where
  projection : view.StateRel src dst.field
  aligned : base % view.ref.shape.align = 0
  signedInt : view.member.ty = .sint
  initialized : dst.field.observed = some n
  fits : Layout.SignedType.sint.fits n = true
  localEntry : dst.locals = scalarEntry n

/-- A successful first step identifies the initialized integer on both sides. -/
def FieldReadRel (n : Int) (lhs rhs : Layout.Value) : Prop :=
  lhs = .signed .sint n ∧ rhs = .signed .sint n

def readLayout (view : Layout.Projection) : Flow.Step Layout.State Stop Layout.Value :=
  fun src => (Layout.semantics.eval (.member view.ref view.field) src).mapError .inl

def readProjected (view : Layout.Projection) : Flow.Step ProjectedState Stop Layout.Value :=
  fun dst => ((view.semantics.eval .read dst.field).mapError .inl).map fun (value, field) =>
    (value, { dst with field })

def resume (target : Scalar.IntType) (code : Scalar.ErasedExpr) (value : Layout.Value) :
    Flow.Step Layout.State Stop Scalar.Value := fun state =>
  match value with
  | .signed .sint n =>
    match code.admit [.int] target with
    | .error stop => .error (.inr stop)
    | .ok expr => ((expr.eval (Scalar.Env.ofRead (scalarRead n))).mapError .inr).map fun result =>
        (⟨target, result⟩, state)
  | _ => .error (.inl .typeMismatch)

def resumeProjected (target : Scalar.IntType) (code : Scalar.ErasedExpr) (value : Layout.Value) :
    Flow.Step ProjectedState Stop Scalar.Value := fun state =>
  match value with
  | .signed .sint _ =>
    match code.admit [.int] target with
    | .error stop => .error (.inr stop)
    | .ok expr => ((Scalar.semantics.eval expr.erase state.locals).mapError .inr).map fun (result, locals) =>
        (result, { state with locals })
  | _ => .error (.inl .typeMismatch)

def run (view : Layout.Projection) (target : Scalar.IntType) (code : Scalar.ErasedExpr) :
    Flow.Step Layout.State Stop Scalar.Value :=
  (readLayout view).bind (resume target code)

def runProjected (view : Layout.Projection) (target : Scalar.IntType) (code : Scalar.ErasedExpr) :
    Flow.Step ProjectedState Stop Scalar.Value :=
  (readProjected view).bind (resumeProjected target code)

end Silmaril.Compiler.C.Compact.LayoutScalar
