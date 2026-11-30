module
public import Silmaril.Formats.Lemon.Semantics.Execution.Defs
import Silmaril.Formats.Lemon.Semantics.Thms

@[expose] public section
namespace Silmaril.Proofs.Formats.Lemon.GrammarDerivation

open Silmaril.Formats.Lemon.Semantics
open Silmaril.Formats.Lemon.Table (Key Lookahead Production RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushQueries)
open Silmaril.Formats.Lemon.Runtime (Decision Entry Halt Machine runFeed)

variable {T : Type} {table : PushQueries} {policy : Policy PushControl} {capacity : Nat}

private theorem window_split {lhs : String} {slots : List Silmaril.Formats.Lemon.Table.Slot}
    {stack : Stack T} (path : Path policy stack) (check : policy.window lhs slots (policy.top stack)) :
    ∃ popped rest target, stack = popped ++ rest ∧ Matches slots (popped.map Frame.label) ∧
      policy.goto (policy.top rest) lhs = some target ∧ Path policy rest := by
  induction slots generalizing stack with
  | nil =>
    cases hit : policy.goto (policy.top stack) lhs with
    | none => simp [Policy.window, hit] at check
    | some target => exact ⟨[], stack, target, rfl, .nil, hit, path⟩
  | cons slot slots ih =>
    cases path with
    | nil => exact False.elim (check.1 rfl)
    | @cons rest frame path edge =>
      have checked := check.2 _ edge rfl
      obtain ⟨popped, base, target, split, slotsMatch, goto, basePath⟩ := ih path checked.2
      exact ⟨frame :: popped, base, target, congrArg (frame :: ·) split,
        .cons checked.1 slotsMatch, goto, basePath⟩

private theorem matches_length {slots : List Silmaril.Formats.Lemon.Table.Slot} {keys : List Key}
    (h : Matches slots keys) : slots.length = keys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

private theorem arity_eq {prod : Production} {popped : Stack T}
    (h : Matches prod.rhs.toList.reverse (popped.map Frame.label)) :
    prod.rhs.size = popped.length := by
  simpa using matches_length h

private theorem top_entry (h : QueryAgreement table policy) (stack : Stack T) :
    (table.machine Tree.leaf).top (stack.map Frame.entry) = policy.top stack := by
  cases stack with
  | nil => exact h.initial.symm
  | cons => rfl

private theorem table_decide (h : QueryAgreement table policy) (q : PushControl) (look : Look T) :
    (table.machine Tree.leaf).decide q look.input = policy.decision q look.key := by
  rw [← h.decide q look.key]
  cases look <;> rfl

private theorem reduce_hook {id : RuleId} {prod : Production} (h : QueryAgreement table policy)
    (rule : policy.production id = some prod) (popped : Stack T) (look : Look T) :
    (syntaxHooksWith table).reduce () () id (popped.map Frame.entry) look.input () =
      (.node id prod.lhs (popped.reverse.map (Tree.eraseFolds ∘ Frame.tree)), (),
        [(look, .node id prod.lhs (popped.reverse.map (Tree.eraseFolds ∘ Frame.tree)))]) := by
  cases look <;> simp [syntaxHooksWith, h.production _ _ rule, Frame.entry, Look.input,
    List.map_reverse, List.map_map, Function.comp_def]

private theorem shift_report (h : QueryAgreement table policy) {stack : Stack T} {target : PushControl}
    {name : String} {token : Token T} {fuel : Nat}
    (chosen : policy.select (policy.top stack) (Look.token token).key =
      (some (.token name), .shift target)) (room : stack.length + 1 < capacity) :
    pushWith table capacity (fuel+1) (.token token) (stack.map Frame.entry) =
      (Outcome.shifted (⟨target, .terminal (.token name), .leaf token⟩ :: stack)).report
        [.shift (.terminal (.token token.name))] := by
  have valid : (table.machine (Tree.leaf (T := T))).validTarget target = true :=
    h.shiftValid _ _ _ (congrArg Prod.snd chosen)
  have minor : (table.machine Tree.leaf).shiftValue token = Tree.leaf token := rfl
  have space : stack.length + 1 ≠ capacity := by omega
  unfold pushWith
  conv => lhs; unfold runFeed
  dsimp only
  rw [table_decide h, top_entry h]
  simp [Policy.decision, chosen, Look.input, valid, minor, space,
    Outcome.report, Frame.entry, Tree.eraseFolds, Tree.major]

private theorem reduce_report (h : QueryAgreement table policy) {id : RuleId} {prod : Production}
    {popped rest : Stack T} {target : PushControl} {fuel : Nat} {look : Look T}
    (chosen : (policy.select (policy.top (popped ++ rest)) look.key).2 = .reduce id)
    (rule : policy.production id = some prod) (arity : prod.rhs.size = popped.length)
    (goto : policy.goto (policy.top rest) prod.lhs = some target)
    (space : rest.length + 1 ≠ capacity) :
    let tree := Tree.node id prod.lhs (popped.reverse.map Frame.tree)
    let observed := Tree.node id prod.lhs (popped.reverse.map (Tree.eraseFolds ∘ Frame.tree))
    let middle : Stack T := ⟨target, policy.gotoLabel (policy.top rest) prod.lhs,
      tree.wrapFolds (policy.fold (policy.top rest) prod.lhs)⟩ :: rest
    let tail := pushWith table capacity fuel look (middle.map Frame.entry)
    pushWith table capacity (fuel+1) look ((popped ++ rest).map Frame.entry) =
      { tail with events := .reduce id :: .effect (look, observed) :: tail.events } := by
  have jump := h.goto _ _ _ _ rule goto
  have enough : ¬ popped.length > popped.length + rest.length := by omega
  have target_eq : (table.machine (Tree.leaf (T := T))).goto id (policy.top rest) = target := jump.1
  have valid : (table.machine (Tree.leaf (T := T))).validTarget target = true := jump.2
  have lhs : (table.machine (Tree.leaf (T := T))).lhs id = .nonterminal prod.lhs := by
    change Key.nonterminal (((table.production id).map Production.lhs).getD "") = _
    rw [h.production _ _ rule]
    rfl
  unfold pushWith
  dsimp only
  conv => lhs; unfold runFeed
  dsimp only
  rw [table_decide h, top_entry h]
  simp only [Policy.decision, chosen, rule, arity, List.length_map, List.length_append,
    enough, ↓reduceIte]
  have drop : ((popped ++ rest).map Frame.entry).drop popped.length = rest.map Frame.entry := by
    rw [List.map_append, List.drop_left' (List.length_map _)]
  have take : ((popped ++ rest).map Frame.entry).take popped.length = popped.map Frame.entry := by
    rw [List.map_append, List.take_left' (List.length_map _)]
  rw [drop, take, top_entry h]
  simp [space, target_eq, valid, reduce_hook h rule, lhs,
    Frame.entry, Tree.major, Tree.wrapFolds_erase, Tree.eraseFolds, Tree.eraseFoldForest_eq_map,
    List.map_map]

private theorem start_report (h : QueryAgreement table policy) {root : Frame PushControl T}
    {eof : T} {fuel : Nat} (chosen : (policy.select root.control .eof).2 = .accept) :
    pushWith table capacity (fuel+1) (.eof eof) [root.entry] = (Outcome.accepted root).report [.accept] := by
  have action := table_decide h root.control (Look.eof eof)
  simp only [Policy.decision, Look.key, chosen] at action
  simp [pushWith, runFeed, Machine.top, Frame.entry, action, syntaxHooksWith, Outcome.report]

theorem derives_push (h : QueryAgreement table policy) {look : Look T} {stack : Stack T}
    {out : Outcome PushControl T} {trace : Trace T} {n : Nat}
    (derivation : Derives policy capacity look stack out trace n) (fuel : Nat) (room : n ≤ fuel) :
    pushWith table capacity fuel look (stack.map Frame.entry) = out.report trace := by
  induction derivation generalizing fuel with
  | terminal input chosen space =>
    subst look
    cases fuel with
    | zero => omega
    | succ fuel => exact shift_report h chosen space
  | start input chosen _ =>
    subst look
    cases fuel with
    | zero => omega
    | succ fuel => exact start_report h chosen
  | @production current outcome _ _ _ _ _ _ _ chosen rule split rhs goto _ space _ ih =>
    subst current
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [reduce_report h chosen rule (arity_eq rhs) goto (Nat.ne_of_lt space), ih fuel (by omega)]
      cases outcome <;> rfl

private theorem agrees_shifted {look : Look T} {stack : Stack T} {out : Outcome PushControl T}
    {trace : Trace T} {n : Nat} (d : Derives policy capacity look stack out trace n) :
    (out.report trace).halt = look.success := by
  induction d with
  | terminal input _ _ => cases input; rfl
  | @production _ outcome _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => cases outcome <;> exact ih
  | start input _ _ => cases input; rfl

theorem push_derives (h : QueryAgreement table policy) (localCert : Local policy)
    {look : Look T} {stack : Stack T} (path : Path policy stack) (fits : stack.length + 1 ≤ capacity)
    {fuel : Nat} (success : (pushWith table capacity fuel look (stack.map Frame.entry)).halt = look.success) :
    ∃ out trace n, n ≤ fuel ∧ Derives policy capacity look stack out trace n ∧
      pushWith table capacity fuel look (stack.map Frame.entry) = out.report trace := by
  induction fuel generalizing stack with
  | zero => cases look <;> simp [pushWith, runFeed, Look.success] at success
  | succ fuel ih =>
    have step := success
    unfold pushWith runFeed at step
    dsimp only at step
    rw [table_decide h, top_entry h] at step
    cases chosen : (policy.select (policy.top stack) look.key).2 with
    | invalid => cases look <;> simp [Policy.decision, chosen, Look.success] at step
    | error => cases look <;> simp [Policy.decision, chosen, syntaxHooksWith, Look.success] at step
    | shift target =>
      cases look with
      | eof payload => simp [Policy.decision, chosen, Look.success, Look.input] at step
      | token item =>
        obtain ⟨name, hit, _⟩ := localCert.shift _ _ _ chosen
        have choice : policy.select (policy.top stack) (Look.token item).key =
            (some (.token name), .shift target) := Prod.ext hit chosen
        have valid : (table.machine (Tree.leaf (T := T))).validTarget target = true :=
          h.shiftValid _ _ _ chosen
        have room : stack.length + 1 < capacity := by
          by_cases fit : stack.length + 1 < capacity
          · exact fit
          · have full : stack.length + 1 = capacity := by omega
            simp [Policy.decision, chosen, Look.input, valid, full,
              Look.success, Silmaril.Formats.Lemon.Runtime.Hooks.onOverflow] at step
        exact ⟨_, _, 1, by omega, .terminal rfl choice room, shift_report h choice room⟩
    | reduce id =>
      have live : policy.LiveTop (policy.top stack) := by
        cases path with
        | nil => exact .inl rfl
        | cons _ edge => exact .inr ⟨_, edge, rfl⟩
      obtain ⟨prod, rule, window⟩ := localCert.reduce _ _ _ live chosen
      obtain ⟨popped, rest, target, split, rhs, goto, restPath⟩ := window_split path window
      subst stack
      have arity := arity_eq rhs
      have room : rest.length + 1 < capacity := by
        by_cases fit : rest.length + 1 < capacity
        · exact fit
        · simp only [List.length_append] at fits
          have full : rest.length + 1 = capacity := by omega
          have enough : ¬ popped.length > popped.length + rest.length := by omega
          cases look <;> simp [Policy.decision, chosen, rule, arity, enough, full,
            Silmaril.Formats.Lemon.Runtime.Hooks.onOverflow, Look.success] at step
      rw [reduce_report h chosen rule arity goto (Nat.ne_of_lt room)] at success
      let tree := Tree.node id prod.lhs (popped.reverse.map Frame.tree)
      let frame : Frame PushControl T := ⟨target, policy.gotoLabel (policy.top rest) prod.lhs,
        tree.wrapFolds (policy.fold (policy.top rest) prod.lhs)⟩
      obtain ⟨fold, edge⟩ := localCert.goto _ _ _ goto
      have middlePath : Path policy (frame :: rest) := .cons restPath edge
      obtain ⟨out, trace, n, bound, next, report⟩ := ih middlePath (Nat.succ_le_of_lt room) success
      refine ⟨out, _, n+1, by omega, .production chosen rule rfl rhs goto fold room next, ?_⟩
      rw [reduce_report h chosen rule arity goto (Nat.ne_of_lt room), report]
      cases out <;> rfl
    | accept =>
      cases stack with
      | nil => cases look <;> simp [Policy.decision, chosen, Look.success] at step
      | cons root rest =>
        cases rest with
        | cons next rest => cases look <;> simp [Policy.decision, chosen, Look.success] at step
        | nil =>
          cases look with
          | token item => simp [Policy.decision, chosen, Look.success, syntaxHooksWith] at step
          | eof eof =>
            cases path with
            | cons _ edge =>
              have start := localCert.root _ _ edge chosen
              exact ⟨_, _, 1, by omega, .start rfl chosen start, start_report h chosen⟩

private theorem suffix_path {popped rest : Stack T} (h : Path policy (popped ++ rest)) :
    Path policy rest := by
  induction popped with
  | nil => exact h
  | cons _ _ ih => cases h with | cons tail _ => exact ih tail

private theorem shifted_path (localCert : Local policy) {look : Look T} {stack middle : Stack T}
    {trace : Trace T} {n : Nat} (d : Derives policy capacity look stack (.shifted middle) trace n)
    (path : Path policy stack) : Path policy middle ∧ middle.length + 1 ≤ capacity := by
  generalize hout : Outcome.shifted middle = out at d
  induction d with
  | terminal _ chosen room =>
    cases hout
    obtain ⟨_, hit, edge⟩ := localCert.shift _ _ _ (congrArg Prod.snd chosen)
    have label := (congrArg Prod.fst chosen).symm.trans hit
    cases label
    exact ⟨.cons path edge, Nat.succ_le_of_lt room⟩
  | start => cases hout
  | production _ _ split _ goto _ _ _ ih =>
    rw [split] at path
    exact ih (.cons (suffix_path path) (localCert.goto _ _ _ goto).2) hout

theorem stream_run (h : QueryAgreement table policy) {eof : T} {tokens : List (Token T)}
    {stack : Stack T} {root : Frame PushControl T} {trace : Trace T} {bound : Nat}
    (d : Stream policy capacity eof tokens stack root trace bound) (fuel : Nat) (enough : bound ≤ fuel) :
    runWith table capacity fuel eof tokens (stack.map Frame.entry) = (Outcome.accepted root).report trace := by
  induction d with
  | eof finish => exact derives_push h finish fuel enough
  | token head _ ih =>
    have headReport := derives_push h head fuel (Nat.le_trans (Nat.le_max_left _ _) enough)
    have tailReport := ih (Nat.le_trans (Nat.le_max_right _ _) enough)
    unfold runWith
    rw [headReport]
    simp [Outcome.report, tailReport]

theorem run_stream (h : QueryAgreement table policy) (localCert : Local policy) {eof : T}
    {tokens : List (Token T)} {stack : Stack T} (path : Path policy stack)
    (fits : stack.length + 1 ≤ capacity) {fuel : Nat}
    (success : (runWith table capacity fuel eof tokens (stack.map Frame.entry)).halt = .accepted) :
    ∃ root trace bound, bound ≤ fuel ∧ Stream policy capacity eof tokens stack root trace bound ∧
      runWith table capacity fuel eof tokens (stack.map Frame.entry) = (Outcome.accepted root).report trace := by
  induction tokens generalizing stack with
  | nil =>
    obtain ⟨out, trace, n, le, d, report⟩ := push_derives h localCert path fits success
    cases out with
    | shifted _ => have bad := agrees_shifted d; contradiction
    | accepted root => exact ⟨root, trace, n, le, .eof d, report⟩
  | cons item tokens ih =>
    have headShift : (pushWith table capacity fuel (.token item) (stack.map Frame.entry)).halt = .shifted := by
      unfold runWith at success
      dsimp only at success
      split at success
      · assumption
      · split at success <;> contradiction
    obtain ⟨out, trace, n, le, d, report⟩ := push_derives h localCert path fits headShift
    cases out with
    | accepted _ => have bad := agrees_shifted d; contradiction
    | shifted middle =>
      obtain ⟨middlePath, middleFits⟩ := shifted_path localCert d path
      have tailSuccess : (runWith table capacity fuel eof tokens (middle.map Frame.entry)).halt = .accepted := by
        simpa [runWith, report, Outcome.report] using success
      obtain ⟨root, tail, k, le', rest, tailReport⟩ := ih middlePath middleFits tailSuccess
      exact ⟨root, trace ++ tail, max n k, Nat.max_le.mpr ⟨le, le'⟩, .token d rest,
        by simp [runWith, report, Outcome.report, tailReport]⟩

theorem run_accepted_iff (h : QueryAgreement table policy) (localCert : Local policy)
    (capacityPositive : 0 < capacity) (fuel : Nat) (tokens : List (Token T))
    (eof : T) (trace : Trace T) :
    runWith table capacity fuel eof tokens [] = ⟨.accepted, [], (), trace⟩ ↔
      ∃ root bound, bound ≤ fuel ∧ Stream policy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens := by
  constructor
  · intro execution
    have success := congrArg Silmaril.Formats.Lemon.Runtime.Report.halt execution
    obtain ⟨root, events, bound, enough, d, report⟩ :=
      run_stream h localCert Path.nil capacityPositive success
    have same := congrArg Silmaril.Formats.Lemon.Runtime.Report.events (report.symm.trans execution)
    change events = trace at same
    subst events
    exact ⟨root, bound, enough, d, d.yield_eq⟩
  · rintro ⟨root, bound, enough, d, _⟩
    exact stream_run h d fuel enough

end Silmaril.Proofs.Formats.Lemon.GrammarDerivation
