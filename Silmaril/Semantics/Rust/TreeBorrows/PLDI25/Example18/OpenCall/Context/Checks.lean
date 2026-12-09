module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open Source (PrimStep)
open OpenCall (callExpr)

private def identityFn : Function := ⟨"arg", .var "arg"⟩

private def table (name : String) : Option Function :=
  if name = "f" then some identityFn else none

private def scalar (n : Int) : Source.Result := .val [.integer n]

private def shifted : ResultRel :=
  fun v w => ∃ n : Int, v = scalar n ∧ w = scalar (n - 1)

private def shadow : Source.Expr :=
  .letE (some "saved") (.var "saved") (.var "saved")

private def programExpr : Source.Expr :=
  .letE (some "saved") (.call (.val [.function "f"]) (.var "input")) shadow

private def incoming : Environment :=
  [("saved", scalar 7, scalar 6), ("input", scalar 41, scalar 40)]

private theorem identity_apply (v : Source.Result) : identityFn.apply v = v.toExpr := by
  simp [identityFn, Function.apply, Expr.subst.eq_1]

private theorem open_program (world : World) : Open table table world shifted programExpr programExpr := by
  have bodies {v w} (pair : shifted v w) : Closed table table world shifted (identityFn.apply v) (identityFn.apply w) := by
    intro t s held
    simp only [identity_apply]
    refine ⟨0, fun n => ?_⟩
    cases n with
    | zero => exact held
    | succ n => exact ⟨held, .inl ⟨v, w, 0, s, by cases v <;> rfl, ⟨rfl, rfl⟩, held, pair⟩⟩
  have frames : OpenFrames table table world shifted
      [.callR (.val [.function "f"]), .letRhs (some "saved") shadow]
      [.callR (.val [.function "f"]), .letRhs (some "saved") shadow] :=
    .cons ⟨open_call_frame (fnT := identityFn) (fnS := identityFn) rfl rfl bodies⟩
      (.cons ⟨open_let_frame (binder := some "saved") (open_let (open_variable "saved") (open_variable "saved"))⟩ .nil)
  exact open_fill frames (open_variable "input")

private theorem incoming_related : RelatedEnv shifted (freeNames programExpr ++ freeNames programExpr) incoming := by
  constructor
  · intro entry member
    simp only [incoming, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨7, rfl, rfl⟩
    · exact ⟨41, rfl, rfl⟩
  · intro name member
    have names : freeNames programExpr = ["input"] := by simp [programExpr, shadow, freeNames]
    simp only [names] at member
    have eq : name = "input" := by simpa using member
    subst name
    simp [incoming]

private def closedExpr (arg : Source.Result) : Source.Expr :=
  .letE (some "saved") (callExpr "f" arg) shadow

private theorem target_subst : close (side Prod.fst incoming) programExpr = closedExpr (scalar 41) := by
  simp [closedExpr, programExpr, shadow, callExpr, scalar, incoming, close, side, Result.toExpr,
    Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_13, Expr.subst.eq_17]

private theorem source_subst : close (side Prod.snd incoming) programExpr = closedExpr (scalar 40) := by
  simp [closedExpr, programExpr, shadow, callExpr, scalar, incoming, close, side, Result.toExpr,
    Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_13, Expr.subst.eq_17]

/-- The source selections follow from open compatibility. A different old
assignment to the let name is masked on both sides, and the pure execution
retains the caller's Reserved ownership and runtime protector. -/
private theorem literal_open_context {rel : ScalarRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {t s : Sparse.State}
    (framed : FramedState rel view owners call tag cell loc (.reserved false) t s) :
    Source.Steps (Entry.Scheduled.Head table) 3 (closedExpr (scalar 41)) t (.val [.integer 41]) t ∧
    ∃ count next, Source.Steps (Entry.Scheduled.Head table) count (closedExpr (scalar 40)) s (.val [.integer 40]) next ∧
      FramedState rel view owners call tag cell loc (.reserved false) t next := by
  let world := FramedState rel view owners call tag cell loc (.reserved false)
  obtain ⟨_, bounded⟩ := open_program world incoming incoming_related t s framed
  have sim := bounded 4
  rw [target_subst, source_subst] at sim
  let v := scalar 41
  let e₁ : Source.Expr := .letE (some "saved") v.toExpr shadow
  let e₂ : Source.Expr := .letE (some "saved") v.toExpr (.var "saved")
  have one : PrimStep (Entry.Scheduled.Head table) (closedExpr v) t e₁ t [] := by
    refine ⟨[.letRhs (some "saved") shadow], _, _, rfl, ?_,
      .inl (.entry (.openCall (.pure (.callPS (show table "f" = some identityFn from rfl)))))⟩
    simp only [e₁, Source.fill, List.foldl_cons, List.foldl_nil, Source.Frame.fill, identity_apply]
  have two : PrimStep (Entry.Scheduled.Head table) e₁ t e₂ t [] := by
    refine ⟨[], _, _, rfl, ?_,
      .inl (.entry (.openCall (.pure (.letPS (r := v) rfl))))⟩
    simp [e₂, shadow, Source.fill, Expr.bindResult, Expr.subst.eq_13, Expr.subst.eq_1]
  have three : PrimStep (Entry.Scheduled.Head table) e₂ t v.toExpr t [] := by
    refine ⟨[], _, _, rfl, ?_,
      .inl (.entry (.openCall (.pure (.letPS (r := v) rfl))))⟩
    simp [Source.fill, Expr.bindResult, Expr.subst.eq_1]
  obtain ⟨count₁, _, b₁, s₁, first, _, sim₁⟩ := match_advance sim rfl one
  obtain ⟨count₂, _, b₂, s₂, second, _, sim₂⟩ := match_advance sim₁ rfl two
  obtain ⟨count₃, _, b₃, s₃, third, _, sim₃⟩ := match_advance sim₂ rfl three
  obtain ⟨w, count₄, next, finish, held, n, eqT, eqS⟩ := match_return (v := v) sim₃ rfl
  have same : (41 : Int) = n := by simpa [v, scalar] using eqT
  subst n
  refine ⟨⟨_, _, one, _, _, two, _, _, three, rfl, rfl⟩, count₁ + count₂ + count₃ + count₄, next, ?_, held⟩
  have trace := trace_append (trace_append (trace_append first second) third) finish
  have value : (41 : Int) - 1 = 40 := by decide
  simpa only [eqS, scalar, Result.toExpr, value] using trace

private def administrative : Source.Expr := seq (.val []) (.val [])

private theorem administrative_step (program : Program) (state : Sparse.State) :
    PrimStep (Entry.Allocation.Head program) administrative state (.val []) state [] :=
  ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.letPS (r := .val []) rfl)))⟩

private theorem administrative_scheduled (program : Program) (state : Sparse.State) :
    PrimStep (Entry.Scheduled.Head program) administrative state (.val []) state [] := by
  obtain ⟨k, a, b, first, last, head⟩ := administrative_step program state
  exact ⟨k, a, b, first, last, .inl head⟩

/-- The concrete target let has an empty source match, justified by the
same expression rank as in the phase scheduler. -/
private theorem ranked_administrative_stutter (target source : Program) (world : World)
    {t s : Sparse.State} (held : world t s) (n : Nat) :
    MatchAt target source world Eq n (Callee.rank (asThread administrative)) administrative t (.val []) s := by
  cases n with
  | zero => exact held
  | succ n =>
    refine ⟨held, .inr ⟨rfl, ⟨_, t, administrative_scheduled target t⟩, ?_⟩⟩
    intro out next step
    cases Entry.Scheduled.primitive_unique (administrative_step target t) step
    refine ⟨0, 0, .val [], s, ⟨rfl, rfl⟩, fun _ => ?_, ?_⟩
    · change 0 < 0 + 0 + 1
      decide
    · cases n with
      | zero => exact held
      | succ _ => exact ⟨held, .inl ⟨.val [], .val [], 0, s, rfl, ⟨rfl, rfl⟩, held, rfl⟩⟩

/-- The target hole has already returned. The source takes a real let step
in its hole before the enclosing result binding can run. -/
private theorem framed_source_completion (target source : Program) (world : World)
    {t s : Sparse.State} (held : world t s) (n : Nat) :
    MatchAt target source world Eq n 0
      (seq (.val []) (.val [])) t (seq administrative (.val [])) s := by
  have frame : FrameRule target source world Eq (.letRhs none (.val [])) (.letRhs none (.val [])) := by
    apply let_frame
    intro _ _ _ t s initial
    refine ⟨0, fun k => ?_⟩
    cases k with
    | zero => exact initial
    | succ _ => exact ⟨initial, .inl ⟨.val [], .val [], 0, s, rfl, ⟨rfl, rfl⟩, initial, rfl⟩⟩
  have hole : MatchAt target source world Eq n 0 (.val []) t administrative s := by
    cases n with
    | zero => exact held
    | succ _ =>
      exact ⟨held, .inl ⟨.val [], .val [], 1, s, rfl,
        ⟨.val [], s, administrative_scheduled source s, rfl, rfl⟩, held, rfl⟩⟩
  exact closed_frame_at frame hole

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
