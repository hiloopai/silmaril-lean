module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open PhaseScheduler (Model Active CleanupPhase)

/-- Forget the residual syntax but retain the actual cleanup ownership phase.
This includes the empty logical payload with a live protector at publication
and the erased token and public byte after exit. -/
@[expose] def CleanupWorld (m : Model) : World :=
  fun t s => ∃ a b, CleanupPhase m (a, t) (b, s)

/-- Interpret the frozen free names by the physical caller cell and call ID. -/
structure CleanupBindings (m : Model) (env : Environment) : Prop where
  cell : env.lookup "x" = some (.place m.cell, .place m.cell)
  token : env.lookup "c" = some (.val [.callId m.call], .val [.callId m.call])

/-- Other assignments in the closing environment are unrestricted. -/
@[expose] def CleanupEntry (m : Model) (env : Environment) : World :=
  fun t s => CleanupBindings m env ∧ Active m t s

/-- The two frozen continuations immediately after the result of g is discarded. -/
@[expose] def suffixWith (cell token : Source.Expr) (target : Bool) : Source.Expr :=
  let rest := seq (.free cell) (seq (.endCall token) (.val []))
  if target then rest else seq (.write (.deref (.copy cell) 1) (.val [.integer 0])) rest

@[expose] def openSuffix (target : Bool) : Source.Expr :=
  suffixWith (.var "x") (.var "c") target

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
