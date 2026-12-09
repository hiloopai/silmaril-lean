module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Entry.Scheduled (focus_unique primitive_unique)
open Source (PrimStep)

theorem close_let (pick : Source.Result × Source.Result → Source.Result) (env : Environment)
    (binder : Option String) (rhs body : Source.Expr) :
    close (side pick env) (.letE binder rhs body) =
      .letE binder (close (side pick env) rhs) (close (side pick (without binder env)) body) := by
  induction env generalizing rhs body with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨name, results⟩ := entry
    by_cases same : binder = some name
    · simpa [side, without, close, Expr.subst.eq_13, same] using
        ih (rhs.subst name (pick results)) body
    · simpa [side, without, close, Expr.subst.eq_13, same] using
        ih (rhs.subst name (pick results)) (body.subst name (pick results))

theorem close_install (pick : Source.Result × Source.Result → Source.Result) (env : Environment)
    (binder : Option String) (results : Source.Result × Source.Result) (body : Source.Expr) :
    close (side pick (install binder results env)) body =
      (close (side pick (without binder env)) body).bindResult binder (pick results) := by
  cases binder <;> simp [install, close, side, Expr.bindResult, List.foldl_append]

private theorem mem_without {binder : Option String} {env : Environment}
    {entry : String × (Source.Result × Source.Result)} :
    entry ∈ without binder env ↔ entry ∈ env ∧ binder ≠ some entry.1 := by
  simp [without]

theorem related_install {rel : ResultRel} {env : Environment} {names : List String}
    {binder : Option String} {v w : Source.Result}
    (original : RelatedEnv rel (names.filter (fun x => binder != some x)) env)
    (pair : rel v w) : RelatedEnv rel names (install binder (v, w) env) := by
  constructor
  · intro entry member
    rw [install, List.mem_append] at member
    rcases member with kept | added
    · exact original.entries _ (mem_without.mp kept).1
    · cases binder with
      | none => cases added
      | some name =>
        have eq : entry = (name, v, w) := by simpa using added
        subst entry
        exact pair
  · intro x member
    by_cases bound : binder = some x
    · subst binder
      simp [install]
    · obtain ⟨entry, atEnv, atName⟩ := List.mem_map.mp (original.covers x (by simp [member, bound]))
      exact List.mem_map.mpr ⟨entry, List.mem_append_left _ (mem_without.mpr ⟨atEnv, atName ▸ bound⟩), atName⟩

private theorem fill_snoc (frames : List Source.Frame) (frame : Source.Frame) (e : Source.Expr) :
    Source.fill (frames ++ [frame]) e = frame.fill (Source.fill frames e) :=
  List.foldl_append

theorem allocation_step {program : Program} {a b : Source.Expr} {t s : Sparse.State}
    (step : PrimStep (Entry.Allocation.Head program) a t b s []) :
    PrimStep (Entry.Scheduled.Head program) a t b s [] := by
  obtain ⟨frames, e, e', atInput, atOutput, head⟩ := step
  exact ⟨frames, e, e', atInput, atOutput, .inl head⟩

theorem plug_step {head : Source.HeadRelation} (frame : Source.Frame)
    {a b : Source.Expr} {t s : Sparse.State} (step : PrimStep head a t b s []) :
    PrimStep head (frame.fill a) t (frame.fill b) s [] := by
  obtain ⟨frames, e, e', rfl, rfl, base⟩ := step
  exact ⟨frames ++ [frame], e, e', (fill_snoc ..).symm, (fill_snoc ..).symm, base⟩

private theorem frame_running (k : Source.Frame) (e : Source.Expr) :
    (k.fill e).toResult = none := by cases k <;> rfl

theorem expr_of_result {e : Source.Expr} {r : Source.Result} (atResult : e.toResult = some r) :
    e = r.toExpr := by
  cases e <;> first | cases atResult; rfl | contradiction

theorem asThread_injective {a b : Source.Expr} (same : asThread a = asThread b) : a = b := by
  have fromResult {e : Source.Expr} {v : Source.Result} (eq : e.toResult = some v) : e = v.toExpr := by
    cases e <;> first | cases eq; rfl | contradiction
  cases atA : a.toResult <;> cases atB : b.toResult <;> simp [asThread, atA, atB] at same
  · exact same
  · subst_vars
    exact (fromResult atA).trans (fromResult atB).symm

theorem match_advance {target source : Program} {world : World} {rel : ResultRel}
    {n rank : Nat} {a b out : Source.Expr} {t s next : Sparse.State}
    (related : MatchAt target source world rel (n + 1) rank a t b s)
    (running : a.toResult = none) (step : PrimStep (Entry.Scheduled.Head target) a t out next []) :
    ∃ count rank' outS nextS, Source.Steps (Entry.Scheduled.Head source) count b s outS nextS ∧
      (count = 0 → rank' < rank) ∧ MatchAt target source world rel n rank' out next outS nextS := by
  obtain ⟨_, returns | moving⟩ := related
  · obtain ⟨_, _, _, _, result, _⟩ := returns
    rw [running] at result
    cases result
  · exact moving.2.2 step

theorem match_return {target source : Program} {world : World} {rel : ResultRel}
    {n rank : Nat} {a b : Source.Expr} {t s : Sparse.State} {v : Source.Result}
    (related : MatchAt target source world rel (n + 1) rank a t b s) (ready : a.toResult = some v) :
    ∃ w count next, Source.Steps (Entry.Scheduled.Head source) count b s w.toExpr next ∧ world t next ∧ rel v w := by
  obtain ⟨_, returns | moving⟩ := related
  · obtain ⟨u, w, count, next, atU, run, held, values⟩ := returns
    cases Option.some.inj (ready.symm.trans atU)
    exact ⟨w, count, next, run, held, values⟩
  · rw [ready] at moving
    cases moving.1

theorem plug_trace {head : Source.HeadRelation} {n : Nat} (frame : Source.Frame)
    {a b : Source.Expr} {t s : Sparse.State} (run : Source.Steps head n a t b s) :
    Source.Steps head n (frame.fill a) t (frame.fill b) s := by
  induction n generalizing a t with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨e, state, first, rest⟩ := run
    exact ⟨frame.fill e, state, plug_step frame first, ih rest⟩

theorem trace_append {head : Source.HeadRelation} {n m : Nat}
    {a b c : Source.Expr} {t s next : Sparse.State}
    (run : Source.Steps head n a t b s) (tail : Source.Steps head m b s c next) :
    Source.Steps head (n + m) a t c next := by
  induction n generalizing a t with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    simpa only [Nat.zero_add] using tail
  | succ n ih =>
    obtain ⟨e, state, first, rest⟩ := run
    rw [Nat.succ_add]
    exact ⟨e, state, first, ih rest⟩

theorem focus_under_frame {program : Program} (frame : Source.Frame)
    {a witness out : Source.Expr} {t witnessState next : Sparse.State}
    (ready : PrimStep (Entry.Scheduled.Head program) a t witness witnessState [])
    (action : PrimStep (Entry.Scheduled.Head program) (frame.fill a) t out next []) :
    ∃ inner, PrimStep (Entry.Scheduled.Head program) a t inner next [] ∧ out = frame.fill inner := by
  obtain ⟨inner, e, _, input, _, head⟩ := ready
  obtain ⟨actual, redex, reduct, before, rfl, head'⟩ := action
  have same : Source.fill actual redex = Source.fill (inner ++ [frame]) e :=
    before.symm.trans ((congrArg frame.fill input).trans (fill_snoc inner frame e).symm)
  obtain ⟨rfl, rfl⟩ := focus_unique head' head same
  exact ⟨_, ⟨inner, _, reduct, input, rfl, head'⟩, fill_snoc ..⟩

theorem closed_frame_across_at {target source : Program} {inner outer : World} {results observe : ResultRel}
    {k l : Source.Frame} (frame : FrameRuleAcross target source inner outer results observe k l)
    (includes : ∀ {t s}, inner t s → outer t s)
    {n rank : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (related : MatchAt target source inner results n rank a t b s) :
    MatchAt target source outer observe n rank (k.fill a) t (l.fill b) s := by
  induction n generalizing a b t s rank with
  | zero => exact includes related
  | succ n ih =>
    obtain ⟨initial, returns | moving⟩ := related
    · obtain ⟨v, w, count, s', atT, finish, held, values⟩ := returns
      rw [expr_of_result atT]
      obtain ⟨outT, outS, t', s'', first, second, rank', later⟩ := frame.resume values held
      refine ⟨includes initial, .inr ⟨frame_running _ _, ⟨outT, t', allocation_step first⟩, ?_⟩⟩
      intro actualT actualState actual
      cases primitive_unique first actual
      exact ⟨count + 1, rank', outS, s'', trace_append (plug_trace l finish) ⟨outS, s'', second, rfl, rfl⟩, nofun, later n⟩
    · obtain ⟨_, ⟨a', t', ready⟩, matching⟩ := moving
      refine ⟨includes initial, .inr ⟨frame_running _ _, ⟨_, t', plug_step k ready⟩, ?_⟩⟩
      intro out next action
      obtain ⟨inner, actual, rfl⟩ := focus_under_frame k ready action
      obtain ⟨count, rank', b', s', follow, decreases, later⟩ := matching actual
      exact ⟨count, rank', _, s', plug_trace l follow, decreases, ih later⟩

theorem closed_frame_at {target source : Program} {world : World} {rel : ResultRel}
    {k l : Source.Frame} (frame : FrameRule target source world rel k l)
    {n rank : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (related : MatchAt target source world rel n rank a t b s) :
    MatchAt target source world rel n rank (k.fill a) t (l.fill b) s :=
  closed_frame_across_at frame (fun held => held) related

theorem closed_fill {target source : Program} {world : World} {rel : ResultRel}
    {k l : List Source.Frame} (frames : List.Forall₂ (FrameRule target source world rel) k l)
    {n rank : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (related : MatchAt target source world rel n rank a t b s) :
    MatchAt target source world rel n rank (Source.fill k a) t (Source.fill l b) s := by
  induction frames generalizing a b with
  | nil => exact related
  | cons frame _ ih => exact ih (closed_frame_at frame related)

theorem let_frame_across {target source : Program} {inner outer : World} {results observe : ResultRel}
    {binder : Option String} {k l : Source.Expr}
    (resume : ∀ {v w t s}, results v w → inner t s →
      AtAll target source outer observe (k.bindResult binder v) t (l.bindResult binder w) s) :
    FrameRuleAcross target source inner outer results observe (.letRhs binder k) (.letRhs binder l) := by
  constructor
  intro v w t s related initial
  have bound {program : Program} (r : Source.Result) (body : Source.Expr) (state : Sparse.State) :
      PrimStep (Entry.Allocation.Head program) (.letE binder r.toExpr body) state
        (body.bindResult binder r) state [] := by
    refine ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.letPS ?_)))⟩
    cases r <;> rfl
  exact ⟨_, _, t, s, bound v k t, allocation_step (bound w l s), resume related initial⟩

theorem let_frame {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {k l : Source.Expr}
    (resume : ∀ {v w}, rel v w → Closed target source world rel (k.bindResult binder v) (l.bindResult binder w)) :
    FrameRule target source world rel (.letRhs binder k) (.letRhs binder l) :=
  let_frame_across (fun h held => resume h _ _ held)

theorem open_frame_from {target source : Program} {initial : Environment → World} {world : World}
    {rel : ResultRel} {k l : Source.Frame} {a b : Source.Expr}
    (frame : OpenFrameRule target source world rel k l)
    (hole : OpenFrom target source initial world rel a b) :
    OpenFrom target source initial world rel (k.fill a) (l.fill b) := by
  intro env related t s held
  have holeNames : RelatedEnv rel (freeNames a ++ freeNames b) env :=
    ⟨related.entries, fun x mem => related.covers x (frame.supports a b x (List.mem_append_left _ mem))⟩
  have frameNames : RelatedEnv rel frame.names env :=
    ⟨related.entries, fun x mem => related.covers x (frame.supports a b x (List.mem_append_right _ mem))⟩
  obtain ⟨rank, matching⟩ := hole env holeNames t s held
  rw [frame.closeTarget, frame.closeSource]
  exact ⟨rank, fun n => closed_frame_at (frame.frame env frameNames) (matching n)⟩

theorem open_frame {target source : Program} {world : World} {rel : ResultRel}
    {k l : Source.Frame} {a b : Source.Expr} (frame : OpenFrameRule target source world rel k l)
    (hole : Open target source world rel a b) :
    Open target source world rel (k.fill a) (l.fill b) :=
  open_frame_from frame hole

def open_let_frame {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {k l : Source.Expr} (body : Open target source world rel k l) :
    OpenFrameRule target source world rel (.letRhs binder k) (.letRhs binder l) where
  names := (freeNames k ++ freeNames l).filter (fun x => binder != some x)
  targetFrame env := .letRhs binder (close (side Prod.fst (without binder env)) k)
  sourceFrame env := .letRhs binder (close (side Prod.snd (without binder env)) l)
  supports := by
    intro a b x member
    simp only [Source.Frame.fill, freeNames, List.mem_append, List.mem_filter, bne_iff_ne] at *
    grind
  closeTarget env a := close_let Prod.fst env binder a k
  closeSource env b := close_let Prod.snd env binder b l
  frame env names := let_frame (fun {v w} related => by
    simpa only [close_install] using body (install binder (v, w) env) (related_install names related))

theorem open_let_from {target source : Program} {initial : Environment → World} {world : World}
    {rel : ResultRel} {binder : Option String} {a b k l : Source.Expr}
    (rhs : OpenFrom target source initial world rel a b) (body : Open target source world rel k l) :
    OpenFrom target source initial world rel (.letE binder a k) (.letE binder b l) :=
  open_frame_from (open_let_frame (binder := binder) body) rhs

theorem open_let {target source : Program} {world : World} {rel : ResultRel}
    {binder : Option String} {a b k l : Source.Expr}
    (rhs : Open target source world rel a b) (body : Open target source world rel k l) :
    Open target source world rel (.letE binder a k) (.letE binder b l) :=
  open_frame (open_let_frame (binder := binder) body) rhs

theorem close_result (env : List (String × Source.Result)) (v : Source.Result) :
    close env v.toExpr = v.toExpr := by
  induction env with
  | nil => rfl
  | cons entry rest ih =>
    have unchanged : v.toExpr.subst entry.1 entry.2 = v.toExpr := by
      cases v <;> simp only [Result.toExpr, Expr.subst.eq_17, Expr.subst.eq_18]
    simpa only [close, List.foldl_cons, unchanged] using ih

theorem close_lookup (pick : Source.Result × Source.Result → Source.Result) {env : Environment}
    {name : String} {values : Source.Result × Source.Result} (found : env.lookup name = some values) :
    close (side pick env) (.var name) = (pick values).toExpr := by
  induction env with
  | nil => cases found
  | cons entry rest ih =>
    obtain ⟨x, result⟩ := entry
    by_cases same : name = x
    · subst x
      have eq : result = values := by simpa using found
      subst result
      change close (side pick rest) ((.var name : Source.Expr).subst name (pick values)) = _
      rw [Expr.subst.eq_1, ite_eq_left rfl]
      exact close_result _ _
    · have different : (name == x) = false := by simpa using same
      have restFound : rest.lookup name = some values := by simpa [List.lookup, different] using found
      change close (side pick rest) ((.var name : Source.Expr).subst x (pick result)) = _
      rw [Expr.subst.eq_1, ite_eq_right same]
      exact ih restFound

private theorem close_var_pair {rel : ResultRel} {name : String} {env : Environment}
    (related : RelatedEnv rel [name] env) :
    ∃ v w, rel v w ∧ close (side Prod.fst env) (.var name) = v.toExpr ∧
      close (side Prod.snd env) (.var name) = w.toExpr := by
  induction env with
  | nil => exact False.elim (by simpa using related.covers name (by simp))
  | cons entry tail ih =>
    obtain ⟨x, v, w⟩ := entry
    by_cases equal : name = x
    · refine ⟨v, w, related.entries (x, v, w) (List.mem_cons_self), ?_, ?_⟩
      · simpa only [side, List.map_cons, close, List.foldl_cons, Expr.subst.eq_1, equal, ite_true]
          using close_result (side Prod.fst tail) v
      · simpa only [side, List.map_cons, close, List.foldl_cons, Expr.subst.eq_1, equal, ite_true]
          using close_result (side Prod.snd tail) w
    · have env : RelatedEnv rel [name] tail := ⟨fun entry mem => related.entries entry (List.mem_cons_of_mem _ mem),
        fun y mem => by
          have eq : y = name := List.mem_singleton.mp mem
          subst y
          simpa [equal] using related.covers name (List.mem_cons_self)⟩
      obtain ⟨a, b, h, left, right⟩ := ih env
      exact ⟨a, b, h, by simpa [side, close, Expr.subst.eq_1, equal] using left,
        by simpa [side, close, Expr.subst.eq_1, equal] using right⟩

theorem open_variable {target source : Program} {world : World} {rel : ResultRel} (name : String) :
    Open target source world rel (.var name) (.var name) := by
  intro env related t s held
  obtain ⟨v, w, results, left, right⟩ := close_var_pair
    (show RelatedEnv rel [name] env from ⟨related.entries, fun x h =>
      related.covers x (by simp [freeNames] at *; exact h)⟩)
  rw [left, right]
  refine ⟨0, fun n => ?_⟩
  cases n with
  | zero => exact held
  | succ n => exact ⟨held, .inl ⟨v, w, 0, s, by cases v <;> rfl, ⟨rfl, rfl⟩, held, results⟩⟩

theorem call_frame {target source : Program} {world : World} {rel : ResultRel}
    {name : String} {fnT fnS : Function}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w)) :
    FrameRule target source world rel (.callR (.val [.function name])) (.callR (.val [.function name])) := by
  constructor
  intro v w t s related initial
  have dispatch {program : Program} {fn : Function} (found : program name = some fn)
      (arg : Source.Result) (state : Sparse.State) :
      PrimStep (Entry.Allocation.Head program) (callExpr name arg) state (fn.apply arg) state [] :=
    ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.callPS found)))⟩
  exact ⟨_, _, t, s, dispatch lookupT v t, allocation_step (dispatch lookupS w s), bodies related t s initial⟩

theorem close_call (env : List (String × Source.Result)) (name : String) (arg : Source.Expr) :
    close env (.call (.val [.function name]) arg) = .call (.val [.function name]) (close env arg) := by
  induction env generalizing arg with
  | nil => rfl
  | cons entry rest ih =>
    simpa only [close, List.foldl_cons, Expr.subst.eq_2, Expr.subst.eq_17] using ih (arg.subst entry.1 entry.2)

def open_call_frame {target source : Program} {world : World} {rel : ResultRel} {name : String}
    {fnT fnS : Function}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w)) :
    OpenFrameRule target source world rel (.callR (.val [.function name])) (.callR (.val [.function name])) where
  names := []
  targetFrame _ := .callR (.val [.function name])
  sourceFrame _ := .callR (.val [.function name])
  supports := by
    intro a b x mem
    simpa only [Source.Frame.fill, freeNames, List.nil_append, List.append_nil] using mem
  closeTarget env a := close_call (side Prod.fst env) name a
  closeSource env b := close_call (side Prod.snd env) name b
  frame _ _ := call_frame lookupT lookupS bodies

theorem open_call {target source : Program} {world : World} {rel : ResultRel} {name : String}
    {fnT fnS : Function} {a b : Source.Expr}
    (lookupT : target name = some fnT) (lookupS : source name = some fnS)
    (bodies : ∀ {v w}, rel v w → Closed target source world rel (fnT.apply v) (fnS.apply w))
    (arg : Open target source world rel a b) :
    Open target source world rel (.call (.val [.function name]) a) (.call (.val [.function name]) b) :=
  open_frame (open_call_frame lookupT lookupS bodies) arg

theorem open_fill_from {target source : Program} {initial : Environment → World} {world : World}
    {rel : ResultRel} {a b : Source.Expr} {k l : List Source.Frame}
    (frames : OpenFrames target source world rel k l) (hole : OpenFrom target source initial world rel a b) :
    OpenFrom target source initial world rel (Source.fill k a) (Source.fill l b) := by
  induction frames generalizing a b with
  | nil => exact hole
  | cons frame _ ih =>
    obtain ⟨rule⟩ := frame
    exact ih (open_frame_from rule hole)

theorem open_fill {target source : Program} {world : World} {rel : ResultRel}
    {a b : Source.Expr} {k l : List Source.Frame}
    (frames : OpenFrames target source world rel k l) (hole : Open target source world rel a b) :
    Open target source world rel (Source.fill k a) (Source.fill l b) :=
  open_fill_from frames hole

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
