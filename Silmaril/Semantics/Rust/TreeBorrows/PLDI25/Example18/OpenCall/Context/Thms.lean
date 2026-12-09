module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Compatibility

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open Source (PrimStep)

/-- Close a let, masking its bound name only in the body. -/
theorem close_let (pick : Source.Result × Source.Result → Source.Result) (env : Environment)
    (binder : Option String) (rhs body : Source.Expr) :
    close (side pick env) (.letE binder rhs body) =
      .letE binder (close (side pick env) rhs) (close (side pick (without binder env)) body) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.close_let pick env binder rhs body

/-- Closing with the result installed agrees with the executable binder substitution. -/
theorem close_install (pick : Source.Result × Source.Result → Source.Result) (env : Environment)
    (binder : Option String) (results : Source.Result × Source.Result) (body : Source.Expr) :
    close (side pick (install binder results env)) body =
      (close (side pick (without binder env)) body).bindResult binder (pick results) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.close_install pick env binder results body

/-- Install related results after deleting the old assignment. -/
theorem related_install {rel : ResultRel} {env : Environment} {names : List String}
    {binder : Option String} {v w : Source.Result}
    (original : RelatedEnv rel (names.filter (fun x => binder != some x)) env)
    (pair : rel v w) : RelatedEnv rel names (install binder (v, w) env) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.related_install original pair

/-- Follow an actual target primitive step with its finite source trace and stutter bound. -/
theorem match_advance {target source : Program} {world : World} {rel : ResultRel}
    {n rank : Nat} {a b out : Source.Expr} {t s next : Sparse.State}
    (related : MatchAt target source world rel (n + 1) rank a t b s)
    (running : a.toResult = none) (step : PrimStep (Entry.Scheduled.Head target) a t out next []) :
    ∃ count rank' outS nextS, Source.Steps (Entry.Scheduled.Head source) count b s outS nextS ∧
      (count = 0 → rank' < rank) ∧ MatchAt target source world rel n rank' out next outS nextS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.match_advance related running step

/-- A compatible frame retains the selected rank and lifts the physical source trace. -/
theorem closed_frame_at {target source : Program} {world : World} {rel : ResultRel}
    {k l : Source.Frame} (frame : FrameRule target source world rel k l)
    {n rank : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (related : MatchAt target source world rel n rank a t b s) :
    MatchAt target source world rel n rank (k.fill a) t (l.fill b) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.closed_frame_at frame related

/-- Compose compatible pairs of physical evaluation frames from the hole out. -/
theorem closed_fill {target source : Program} {world : World} {rel : ResultRel}
    {k l : List Source.Frame} (frames : List.Forall₂ (FrameRule target source world rel) k l)
    {n rank : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (related : MatchAt target source world rel n rank a t b s) :
    MatchAt target source world rel n rank (Source.fill k a) t (Source.fill l b) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.closed_fill frames related

/-- At a real LetPS reduction, the bound results enter the certified continuation. -/
theorem let_frame {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {k l : Source.Expr}
    (resume : ∀ {v w}, rel v w → Closed target source world rel (k.bindResult binder v) (l.bindResult binder w)) :
    FrameRule target source world rel (.letRhs binder k) (.letRhs binder l) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.let_frame resume

/-- Lift an open term through a frame whose closing and physical resumption laws are certified. -/
theorem open_frame {target source : Program} {world : World} {rel : ResultRel}
    {k l : Source.Frame} {a b : Source.Expr} (frame : OpenFrameRule target source world rel k l)
    (hole : Open target source world rel a b) :
    Open target source world rel (k.fill a) (l.fill b) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_frame frame hole

/-- Close a let frame while masking exactly its binder. -/
def open_let_frame {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {k l : Source.Expr} (body : Open target source world rel k l) :
    OpenFrameRule target source world rel (.letRhs binder k) (.letRhs binder l) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_let_frame body

/-- Close an argument frame for a call with a literal function name. -/
def open_call_frame {target source : Program} {world : World} {rel : ResultRel} {name : String}
    {fnT fnS : Function}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w)) :
    OpenFrameRule target source world rel (.callR (.val [.function name])) (.callR (.val [.function name])) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_call_frame lookupT lookupS bodies

/-- Closing the open RHS and body relations proves the frozen let compatibility rule. -/
theorem open_let {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {a b k l : Source.Expr}
    (rhs : Open target source world rel a b) (body : Open target source world rel k l) :
    Open target source world rel (.letE binder a k) (.letE binder b l) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_let rhs body

/-- An open variable returns the two related results supplied by the closing environment. -/
theorem open_variable {target source : Program} {world : World} {rel : ResultRel} (name : String) :
    Open target source world rel (.var name) (.var name) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_variable name

/-- Dispatch the installed bodies at related actual arguments. -/
theorem call_frame {target source : Program} {world : World} {rel : ResultRel}
    {name : String} {fnT fnS : Function}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w)) :
    FrameRule target source world rel (.callR (.val [.function name])) (.callR (.val [.function name])) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.call_frame lookupT lookupS bodies

/-- Lift an open argument under a supported named call. -/
theorem open_call {target source : Program} {world : World} {rel : ResultRel} {name : String}
    {fnT fnS : Function} {a b : Source.Expr}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w))
    (arg : Open target source world rel a b) :
    Open target source world rel (.call (.val [.function name]) a) (.call (.val [.function name]) b) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_call lookupT lookupS bodies arg

/-- Lift an open term through paired stacks of admitted evaluation frames. -/
theorem open_fill {target source : Program} {world : World} {rel : ResultRel}
    {a b : Source.Expr} {k l : List Source.Frame}
    (frames : OpenFrames target source world rel k l) (hole : Open target source world rel a b) :
    Open target source world rel (Source.fill k a) (Source.fill l b) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_fill frames hole

/-- Observe a target return after completing any finite source tail. -/
theorem match_return {target source : Program} {world : World} {rel : ResultRel}
    {n rank : Nat} {a b : Source.Expr} {t s : Sparse.State} {v : Source.Result}
    (related : MatchAt target source world rel (n + 1) rank a t b s) (ready : a.toResult = some v) :
    ∃ w count next, Source.Steps (Entry.Scheduled.Head source) count b s w.toExpr next ∧ world t next ∧ rel v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.match_return related ready

/-- Run one no-fork primitive step under an additional evaluation frame. -/
theorem plug_step {head : Source.HeadRelation} (frame : Source.Frame)
    {a b : Source.Expr} {t s : Sparse.State} (step : PrimStep head a t b s []) :
    PrimStep head (frame.fill a) t (frame.fill b) s [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.plug_step frame step

/-- Lift every physical source step through the same evaluation frame. -/
theorem plug_trace {head : Source.HeadRelation} {n : Nat} (frame : Source.Frame)
    {a b : Source.Expr} {t s : Sparse.State} (run : Source.Steps head n a t b s) :
    Source.Steps head n (frame.fill a) t (frame.fill b) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.plug_trace frame run

/-- Concatenate exact no-fork physical traces. -/
theorem trace_append {head : Source.HeadRelation} {n m : Nat}
    {a b c : Source.Expr} {t s next : Sparse.State}
    (run : Source.Steps head n a t b s) (tail : Source.Steps head m b s c next) :
    Source.Steps head (n + m) a t c next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.trace_append run tail

/-- Invert an actual framed selection when the hole is enabled. -/
theorem focus_under_frame {program : Program} (frame : Source.Frame)
    {a witness out : Source.Expr} {t witnessState next : Sparse.State}
    (ready : PrimStep (Entry.Scheduled.Head program) a t witness witnessState [])
    (action : PrimStep (Entry.Scheduled.Head program) (frame.fill a) t out next []) :
    ∃ inner, PrimStep (Entry.Scheduled.Head program) a t inner next [] ∧ out = frame.fill inner :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.focus_under_frame frame ready action

/-- Lift a framed open expression with a specialized incoming world. -/
theorem open_frame_from {target source : Program} {initial : Environment → World} {world : World}
    {rel : ResultRel} {k l : Source.Frame} {a b : Source.Expr}
    (frame : OpenFrameRule target source world rel k l)
    (hole : OpenFrom target source initial world rel a b) :
    OpenFrom target source initial world rel (k.fill a) (l.fill b) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_frame_from frame hole

/-- The open let rule accepts an RHS with a specialized incoming world. -/
theorem open_let_from {target source : Program} {initial : Environment → World} {world : World}
    {rel : ResultRel} {binder : Option String} {a b k l : Source.Expr}
    (rhs : OpenFrom target source initial world rel a b) (body : Open target source world rel k l) :
    OpenFrom target source initial world rel (.letE binder a k) (.letE binder b l) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_let_from rhs body

/-- Lift stacks of paired evaluation frames from a specialized incoming world. -/
theorem open_fill_from {target source : Program} {initial : Environment → World} {world : World}
    {rel : ResultRel} {a b : Source.Expr} {k l : List Source.Frame}
    (frames : OpenFrames target source world rel k l) (hole : OpenFrom target source initial world rel a b) :
    OpenFrom target source initial world rel (Source.fill k a) (Source.fill l b) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.open_fill_from frames hole

/-- Closing leaves a literal result unchanged. -/
theorem close_result (env : List (String × Source.Result)) (v : Source.Result) :
    close env v.toExpr = v.toExpr :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.close_result env v

/-- Embed an allocation-fragment reduction into the combined scheduled runtime. -/
theorem allocation_step {program : Program} {a b : Source.Expr} {t s : Sparse.State}
    (step : PrimStep (Entry.Allocation.Head program) a t b s []) :
    PrimStep (Entry.Scheduled.Head program) a t b s [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.allocation_step step

/-- Lift through frames that resume from a stronger inner world and a different result relation. -/
theorem closed_frame_across_at {target source : Program} {inner outer : World} {results observe : ResultRel}
    {k l : Source.Frame} (frame : FrameRuleAcross target source inner outer results observe k l)
    (includes : ∀ {t s}, inner t s → outer t s)
    {n rank : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (related : MatchAt target source inner results n rank a t b s) :
    MatchAt target source outer observe n rank (k.fill a) t (l.fill b) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.closed_frame_across_at frame includes related

/-- Bind related results and pass the actual inner-world evidence to the continuation. -/
theorem let_frame_across {target source : Program} {inner outer : World} {results observe : ResultRel}
    {binder : Option String} {k l : Source.Expr}
    (resume : ∀ {v w t s}, results v w → inner t s →
      AtAll target source outer observe (k.bindResult binder v) t (l.bindResult binder w) s) :
    FrameRuleAcross target source inner outer results observe (.letRhs binder k) (.letRhs binder l) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.let_frame_across resume

/-- Closing a free variable uses the first matching paired environment entry. -/
theorem close_lookup (pick : Source.Result × Source.Result → Source.Result) {env : Environment}
    {name : String} {values : Source.Result × Source.Result} (found : env.lookup name = some values) :
    close (side pick env) (.var name) = (pick values).toExpr :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.close_lookup pick found

/-- Closing commutes with a call whose function name is literal. -/
theorem close_call (env : List (String × Source.Result)) (name : String) (arg : Source.Expr) :
    close env (.call (.val [.function name]) arg) = .call (.val [.function name]) (close env arg) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.close_call env name arg

/-- A recognized result is the expression of that result. -/
theorem expr_of_result {e : Source.Expr} {r : Source.Result} (atResult : e.toResult = some r) :
    e = r.toExpr :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.expr_of_result atResult

/-- Recover exact primitive syntax from the thread representation. -/
theorem asThread_injective {a b : Source.Expr} (same : asThread a = asThread b) : a = b :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.asThread_injective same

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
