module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

/-- The source-indexed contract of one installed function. The two applied
bodies run under the interpretation of their actual arguments. -/
@[expose] def LookupRelAt (target source : Program) (name : String) (args returns : ResultRel)
    (bodyWorld : Source.Result → Source.Result → World) : Prop :=
  ∀ fnS, source name = some fnS →
    ∃ fnT, target name = some fnT ∧
      ∀ v w, args v w →
        Closed target source (bodyWorld v w) returns (fnT.apply v) (fnS.apply w)

/-- Source-indexed contracts for the whole table. -/
@[expose] def LookupRel (target source : Program) (args returns : ResultRel)
    (bodyWorld : String → Source.Result → Source.Result → World) : Prop :=
  ∀ name, LookupRelAt target source name args returns (bodyWorld name)

/-- The certified Active instance retains the private heaplets from call
entry and authorizes the public sites requested by the actual arguments. -/
structure CallOwnership (m : PhaseScheduler.Model) (sites : Sparse.Place → Prop)
    (entryT entryS t s : Sparse.State) : Prop where
  active : PhaseScheduler.Active m t s
  permitted : ∀ p, sites p → m.allowed p
  retained : PreservesCaller m.activeView m.owners m.loc entryT entryS t s

/-- Literal call to g with the incoming closure argument still free. -/
@[expose] def openBeforeG (target : Bool) : Source.Expr :=
  seq (.call (.val [.function "g"]) (.var "g_closure_arg")) (openSuffix target)

/-- The closing environment fixes the caller operands and the actual
related pair of closure arguments. Its selected callee owns the Active frame. -/
@[expose] def BeforeGEntry (m : PhaseScheduler.Model) (args : ResultRel)
    (sites : String → Source.Result → Source.Result → Sparse.Place → Prop)
    (entryT entryS : Sparse.State) (env : Environment) : World :=
  fun t s => ∃ v w, env.lookup "g_closure_arg" = some (v, w) ∧ args v w ∧
    CleanupBindings m env ∧ CallOwnership m (sites "g" v w) entryT entryS t s

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
