module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Resumption
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Owned
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.AfterG

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open PhaseScheduler (Model)

/-- Resolve actual installed lookup and match physical call dispatch before using the body contract. -/
theorem lookup_call {target source : Program} {args returns : ResultRel}
    {bodyWorld : String → Source.Result → Source.Result → World}
    (tables : LookupRel target source args returns bodyWorld)
    {name : String} {fnS : Function} (installed : source name = some fnS)
    {v w : Source.Result} (related : args v w) :
    Closed target source (bodyWorld name v w) returns (callExpr name v) (callExpr name w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.lookup_call tables installed related

/-- Read the actual installed lookup from any physical literal call selection. -/
theorem installed_of_source_call {program : Program} {name : String} {arg : Source.Result}
    {t s : Sparse.State} {out : Source.Expr}
    (actual : Source.PrimStep (Entry.Scheduled.Head program) (callExpr name arg) t out s []) :
    ∃ fn, program name = some fn ∧ out = fn.apply arg ∧ s = t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.installed_of_source_call actual

/-- Obtain the source lookup from selected source progress and use the checked body contract. -/
theorem lookup_call_of_source_ready {target source : Program} {args returns : ResultRel}
    {bodyWorld : String → Source.Result → Source.Result → World}
    (tables : LookupRel target source args returns bodyWorld)
    {name : String} {v w : Source.Result} (related : args v w) {t s : Sparse.State}
    (held : bodyWorld name v w t s)
    (ready : Concurrent.Reducible (Entry.Scheduled.Step source) s (callExpr name w)) :
    AtAll target source (bodyWorld name v w) returns (callExpr name v) t (callExpr name w) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.lookup_call_of_source_ready tables related held ready

/-- Resume using the contract of just the called function. -/
theorem resume_lookup_at {target source : Program} {args returns observe : ResultRel}
    {name : String} {bodyWorld : Source.Result → Source.Result → World} {outer : World}
    (tables : LookupRelAt target source name args returns bodyWorld)
    {fnS : Function} (installed : source name = some fnS)
    {v w : Source.Result} (related : args v w)
    {binder : Option String} {k l : Source.Expr}
    (widen : ∀ {t s}, bodyWorld v w t s → outer t s)
    (resume : ∀ {rt rs t s}, returns rt rs → bodyWorld v w t s →
      AtAll target source outer observe (k.bindResult binder rt) t (l.bindResult binder rs) s)
    {t s : Sparse.State} (held : bodyWorld v w t s) :
    AtAll target source outer observe (.letE binder (callExpr name v) k) t
      (.letE binder (callExpr name w) l) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.resume_lookup_at tables installed related widen resume held

/-- Dispatch using the contract of just the called function. -/
theorem lookup_call_at {target source : Program} {args returns : ResultRel}
    {name : String} {bodyWorld : Source.Result → Source.Result → World}
    (tables : LookupRelAt target source name args returns bodyWorld)
    {fnS : Function} (installed : source name = some fnS)
    {v w : Source.Result} (related : args v w) :
    Closed target source (bodyWorld v w) returns (callExpr name v) (callExpr name w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.lookup_call_at tables installed related

/-- Run the looked-up bodies under their own world, then bind the returned results with their ownership. -/
theorem resume_lookup {target source : Program} {args returns observe : ResultRel}
    {bodyWorld : String → Source.Result → Source.Result → World} {outer : World}
    (tables : LookupRel target source args returns bodyWorld)
    {name : String} {fnS : Function} (installed : source name = some fnS)
    {v w : Source.Result} (related : args v w)
    {binder : Option String} {k l : Source.Expr}
    (widen : ∀ {t s}, bodyWorld name v w t s → outer t s)
    (resume : ∀ {rt rs t s}, returns rt rs → bodyWorld name v w t s →
      AtAll target source outer observe (k.bindResult binder rt) t (l.bindResult binder rs) s)
    {t s : Sparse.State} (held : bodyWorld name v w t s) :
    AtAll target source outer observe (.letE binder (callExpr name v) k) t
      (.letE binder (callExpr name w) l) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.resume_lookup tables installed related widen resume held

/-- Lift the certified body matcher through a caller invariant transported by its checked frame effects. -/
theorem framed_body {m : Model} {returns : ResultRel} {world : World} {phase : Permission}
    (frame : ∀ {t s}, world t s → Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag
      m.cell.location m.loc phase t s)
    (transport : ∀ {t s t' s'}, world t s →
      Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location m.loc phase t' s' →
      PreservesCaller m.view m.owners m.loc t s t' s' → world t' s')
    {a b : Source.Expr} (body : Callee.Body m.allowed m.scalarRel returns a b) :
    Closed m.targetProgram m.sourceProgram world returns a b :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.framed_body frame transport body

/-- Derive the ranked local body contract from the checked store and administrative grammar. -/
theorem certified_body {m : Model} {returns : ResultRel} {sites : Sparse.Place → Prop}
    {entryT entryS : Sparse.State} {a b : Source.Expr} (body : Callee.Body sites m.scalarRel returns a b) :
    Closed m.targetProgram m.sourceProgram (CallOwnership m sites entryT entryS) returns a b :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.certified_body body

/-- Build the source-indexed lookup interpretation for argument-authorized bodies. -/
theorem certified_lookup (m : Model) {args returns : ResultRel}
    (sites : String → Source.Result → Source.Result → Sparse.Place → Prop)
    (entryT entryS : Sparse.State)
    (bodies : ∀ name fnS, m.sourceProgram name = some fnS →
      ∃ fnT, m.targetProgram name = some fnT ∧
        ∀ v w, args v w → Callee.Body (sites name v w) m.scalarRel returns (fnT.apply v) (fnS.apply w)) :
    LookupRel m.targetProgram m.sourceProgram args returns
      (fun name v w => CallOwnership m (sites name v w) entryT entryS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.certified_lookup m sites entryT entryS bodies

/-- Resume the literal open suffix using the ownership returned by the looked-up g. -/
theorem open_g_cleanup (m : Model) {args returns observe : ResultRel}
    {sites : String → Source.Result → Source.Result → Sparse.Place → Prop}
    {entryT entryS : Sparse.State}
    (tables : LookupRel m.targetProgram m.sourceProgram args returns
      (fun name v w => CallOwnership m (sites name v w) entryT entryS))
    {fnS : Function} (installed : m.sourceProgram "g" = some fnS)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : observe (.val []) (.val [])) :
    OpenFrom m.targetProgram m.sourceProgram (BeforeGEntry m args sites entryT entryS)
      (CleanupWorld m) observe (openBeforeG true) (openBeforeG false) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.open_g_cleanup m tables installed zero empty

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
