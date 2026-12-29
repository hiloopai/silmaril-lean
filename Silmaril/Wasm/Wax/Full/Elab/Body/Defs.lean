module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Depth.Defs

@[expose] public section

/-! # The shared dispatcher

`instruction` of `src/lib-wax/typing.ml` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). The dispatcher itself handles:
* the numeric lane: literals (`Elab.Literal`), `char` (an `i32`), the operators
  (`Elab.Numeric`), and conversions and ascriptions (`Elab.Conversion`);
* the locals lane (`type_variable_access`, `type_let`): `get` of a local or global,
  `set` including `x op= e`, `tee`, `let` in all its forms, `sequence`, `nop`.

Every other instruction is offered to the registered lanes in order (`Elab.Lane`,
`Elab.Registry`). An instruction no lane takes is reported with its owning lane.

Local types are always concrete:
* an annotated binding takes its annotation, and the initializer is checked against it;
* an unannotated binding takes the initializer's type, with flexible literals pinned
  at their default (`resolve_omitted_valtype`);
* reading a variable gives a fresh cell holding its type.

The dispatcher is a total function of explicit fuel (`elabAt`, `dispatchFuel`): each step
(`elabDescWith`) takes the recursion as a parameter, so properties of the dispatcher can be
proved by induction on the fuel.

**No nesting cap.** Running out of fuel is not an error. When `elabAt` reaches fuel `0` at an
instruction `i`, it continues with the fuel loop (`elabFuel`) at a budget computed from `i`'s
own syntax (`elabBudget i`, from its nesting depth `nestDepth`). So an instruction is never
refused for being nested more than `dispatchFuel` deep, and no caller chooses the fuel. The
`n + 1` steps, `elabWith = elabAt dispatchFuel` and the hooks are unchanged; only the
exhausted-fuel equation is new. `Elab.Total` proves that the result does not depend on the fuel
on any syntax class where the step descends (`DescendsOn`).
-/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- The dispatcher's initial fuel (`elabWith = elabAt dispatchFuel`). It is not a cap: when it
runs out at an instruction `i`, the dispatcher continues at `i`'s own budget (`elabBudget`). -/
def dispatchFuel : Nat := 100000

/-- The fuel the dispatcher continues with at an instruction `i` when its fuel runs out:
`4 * nestDepth i + 2`. It is computed from `i`'s syntax alone. It admits a descent measure up to
twice the nesting depth (one re-dispatched wrapper per source level, such as `tailCall` to
`call`), with a check-position step on top (`Elab.Total`). -/
def elabBudget (i : Instr Loc) : Nat := 4 * nestDepth i + 2

/-- The hooks a lane receives, from the dispatcher's recursion: `ei` elaborates an
instruction, `ec` elaborates one in check position. -/
def hooksOf (cfg : Config) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr) : Hooks :=
  { elabInstr := ei, elabSeq := fun body => seqWith ei body, refs := cfg.refs
    elabChecked := ec
    elabSeqAt := fun r body => seqWith ei body (r.map (·, ec))
    elabSeqFrom := fun entry r body => seqWith ei body (r.map (·, ec)) (initial := entry) }

/-- The production cast-lane offer with an explicit fallback continuation.

This is the cast branch's registered-lane loop factored verbatim. It keeps the registered
order, early-return behavior, state transitions, and fallback continuation unchanged. -/
def castOfferWith (cfg : Config) (hooks : Hooks) (i : Instr Loc)
    (fallback : ElabM TypedInstr) : ElabM TypedInstr := do
  for l in cfg.lanes do
    if let some r ← l.run hooks i then return r
  fallback

/-- One step of the dispatcher on `i`, with every recursive elaboration (of operands, and in
the lanes' hooks) done by `ei` and `ec`. -/
def elabDescWith (cfg : Config) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr) (i : Instr Loc) : ElabM TypedInstr := do
  let loc := i.info
  let mk (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr := .mk d (annot cells loc) i.hints
  -- Offer the instruction to the registered lanes.
  let hooks := hooksOf cfg ei ec
  let offer : ElabM TypedInstr := do
    for l in cfg.lanes do
      if let some r ← l.run hooks i then return r
    fail loc s!"not elaborated yet: owned by the {laneOf i.desc} lane"
  match i.desc with
  | .int s => return mk (.int s) #[← fresh (Literal.intType s)]
  | .float s => return mk (.float s) #[← fresh (Literal.floatType s)]
  | .char c => return mk (.char c) #[← fresh (.valtype i32)]
  | .nop => return mk .nop #[]
  | .hole => do
    -- A hole stands for a value its statement took off the stack (`Elab.seqWith`).
    match ← takeHole loc with
    | some c => return mk .hole #[c]
    | none => fail loc "Expecting 1 value(s) from the stack, but there are 0."
  | .binOp op a b => do
    let a' ← ei a
    let b' ← ei b
    let ca ← one a'
    let cb ← one b'
    let isRefish (t : InferredType) : Bool := match t with
      | .valtype ⟨.ref _, _⟩ | .null | .unknownRef => true
      | _ => false
    let refOperand := isRefish (← getT ca) || isRefish (← getT cb)
    let c ← match op.desc, refOperand with
      | .eq, true | .ne, true => do
        match ← cfg.refs.eq op.loc ca cb with
        | some c => pure c
        | none => typeBinOp op ca cb
      | _, _ => typeBinOp op ca cb
    return mk (.binOp op a' b') #[c]
  | .unOp op a => do
    let a' ← ei a
    let c ← typeUnOp op (← one a')
    return mk (.unOp op a') #[c]
  | .cast v typ => castOfferWith cfg hooks i do
    -- A lane may own a conversion of its own forms (the memory lane's narrow atomic
    -- loads, the gc lane's reference casts); otherwise it is numeric.
    let v' ← ei v
    let c ← typeConversion loc (← one v') typ
    return mk (.cast v' typ) #[c]
  | .get x => do
    match ← resolveVariable x with
    | .local_ l =>
      if (← get).uninit.contains l.cell then
        fail x.loc s!"The local variable '{x.desc}' has not been initialized."
      return mk (.get x) #[← fresh (← getT l.cell)]
    | .global _ t => return mk (.get x) #[← fresh (.valtype (← resolveValType x.loc t))]
    -- A function used as a value (`ref.func`) belongs to the gc lane.
    | .func _ => offer
  | .set x op v => do
    let target ← match ← resolveVariable x with
      | .local_ l => match ← getT l.cell with
        | .valtype t => pure t
        | _ => fail x.loc "a local's type is not settled"
      | .global m t => if m then resolveValType x.loc t else fail x.loc s!"global `{x.desc}` is immutable"
      | .func _ => fail x.loc s!"cannot assign to function `{x.desc}`"
    let v' ← if op.isNone then hooks.elabChecked target v else ei v
    let cv ← one v'
    -- The local is initialized once its value is computed.
    if let .local_ l ← resolveVariable x then
      if op.isNone then modify fun s => { s with uninit := s.uninit.erase l.cell }
    match op with
    | none => checkWith hooks v.info cv target
    | some o => do
      let cx ← fresh (.valtype target)
      let r ← typeBinOp o cx cv
      checkWith hooks o.loc r target
    return mk (.set x op v') #[]
  | .tee x v => do
    let v' ← ei v
    match ← resolveVariable x with
    | .local_ l => do
      modify fun s => { s with uninit := s.uninit.erase l.cell }
      match ← getT l.cell with
      | .valtype t => do checkWith hooks v.info (← one v') t; return mk (.tee x v') #[← fresh (.valtype t)]
      | _ => fail x.loc "a local's type is not settled"
    | _ => fail x.loc "only a local can be teed"
  | .let_ pats none => do
    -- A binding with neither a type nor an initializer has no type (upstream crashes on
    -- it; the intended outcome is a rejection).
    if pats.any (fun (n, t) => n.isSome && t.isNone) then
      fail loc "A `let` without an initializer needs a type annotation."
    for (n, t) in pats do
      if let (some n, some t) := (n, t) then
        let ity ← resolveValType n.loc t
        let c ← fresh (.valtype ity)
        bindLocal n.desc c n.loc
        -- A non-null reference has no default: it must be assigned before it is read.
        if let .ref ⟨false, _⟩ := ity.typ then
          modify fun s => { s with uninit := c :: s.uninit }
    return mk (.let_ pats none) #[]
  | .let_ pats (some v) => do
    -- A single annotated binding elaborates its initializer in check position.
    let v' ← match pats with
      | [(_, some t)] => do hooks.elabChecked (← resolveValType v.info t) v
      | _ => ei v
    let cells := v'.info.cells
    unless cells.size == pats.length do
      fail v.info s!"expected {pats.length} values, the initializer provides {cells.size}"
    let mut pats' := #[]
    for ((n, t), c) in pats.zip cells.toList do
      let ity ← match t with
        | some t => do let ity ← resolveValType v.info t; checkWith hooks v.info c ity; pure ity
        | none => resolveOmitted v.info c
      if let some n := n then bindLocal n.desc (← fresh (.valtype ity)) n.loc
      -- The typed tree records the binding's settled type for the lowering; a type
      -- inferred from an alias-declared value is written with the alias.
      pats' := pats'.push (n, some (t.getD ity.toValType))
    return mk (.let_ pats'.toList (some v')) #[]
  | .sequence is => do
    -- A comma list contributes one cell per item (upstream `Sequence` and `expression_type`).
    let is' ← is.mapM ei
    let cells ← is'.mapM one
    return mk (.sequence is') cells.toArray
  | .ifAnnotation c th el => do
    -- A statement-level `#[if]` that `-D` leaves open. The pipeline type-checks every
    -- configuration on its own (`Pipeline.checkConfigurations`); here the branches are
    -- typed in turn, for the lowering. What a branch starts from and what it shares:
    -- * the operand stack: each branch starts from the whole stack the statements
    --   before the guard left (`seqWith` hands it over as `blockArgs`), as upstream
    --   inlines the chosen branch; a missing `#[else]` passes the stack through;
    -- * reachability: reset to the entry's before each branch;
    -- * local scopes: each branch has its own (`seqWith` restores them);
    -- * definite initialization: each branch starts from the entry's; afterwards a
    --   local counts as initialized when every branch that falls through initialized
    --   it (a missing `#[else]` initializes nothing);
    -- * labels and the inference store are shared: branches to outer labels and type
    --   constraints from either branch hold afterwards.
    -- With owner replay (`Config.replay`), the case above: each run takes its own side.
    -- Otherwise, the stack after the statement is the falling-through exits' stacks,
    -- joined (a single falling-through exit is taken as is); falling-through exits of
    -- unequal heights are not lowered yet, and equal heights with incompatible types
    -- fail the join.
    if let some ownerRun := cfg.replay then
      -- Owner replay: this run elaborates its own side only, from its own path's stack,
      -- locals and initialization state, as upstream types each run.
      let env ← read
      let some d := env.selection loc
        | fail loc "not lowered yet: a run replays past a conditional it does not reach (module lane)"
      let start ← get
      let entry := start.blockArgs
      modify fun s => { s with blockArgs := #[] }
      let chosen := if d then some th else el
      let unfilled0 := start.unfilled
      let (chosen', cells, reach, uninit) ← match chosen with
        | some b => do
          let (b', sb, rb) ← hooks.elabSeqFrom entry none b.desc
          pure (some (⟨b', b.loc⟩ : Located (List TypedInstr)), sb, rb, (← get).seqUninit)
        | none => pure (none, entry, true, start.uninit)
      -- Recorded only when complete: no placeholder was left inside it.
      if let some b' := chosen' then
        if ownerRun loc d == some env.run && (← get).unfilled == unfilled0 then
          modify fun s => { s with replayed := ((loc, d), b'.desc) :: s.replayed }
      -- The other side is its owner run's recording. Inside a recorded branch, that owner
      -- is replayed before this run. Elsewhere, a run replayed before the final one may
      -- find no recording yet; it leaves a placeholder, which it never records or lowers.
      -- The final run (the one lowered) requires every recording.
      let recorded (b : Located (List (Instr Loc))) (side : Bool) : ElabM (Located (List TypedInstr)) := do
        match (← get).replayed.lookup (loc, side) with
        | some ts => pure ⟨ts, b.loc⟩
        | none =>
          if env.replayFinal && !cfg.replayPartial then
            fail loc "not lowered yet: no owner-run elaboration recorded for a branch (module lane)"
          else do
            modify fun s => { s with unfilled := s.unfilled + 1 }
            pure ⟨[], b.loc⟩
      let th' ← match d, chosen' with
        | true, some b' => pure b'
        | _, _ => recorded th true
      let el' ← match d, el with
        | false, _ => pure chosen'
        | true, some b => some <$> recorded b false
        | true, none => pure none
      modify fun s => { s with reachable := start.reachable && reach, uninit }
      return mk (.ifAnnotation c th' el') cells
    let start ← get
    let entry := start.blockArgs
    modify fun s => { s with blockArgs := #[] }
    let initializedBy (after : List Cell) : List Cell := start.uninit.filter (· ∉ after)
    let (th', st, rt) ← hooks.elabSeqFrom entry none th.desc
    let thInit := initializedBy (← get).seqUninit
    modify fun s => { s with reachable := start.reachable }
    let el' ← el.mapM fun b => do
      let (b', sb, rb) ← hooks.elabSeqFrom entry none b.desc
      pure ((⟨b', b.loc⟩ : Located (List TypedInstr)), sb, rb, initializedBy (← get).seqUninit)
    -- The exits that fall through, each with the locals it initialized.
    let exits : List (Array Cell × List Cell) := (if rt then [(st, thInit)] else []) ++
      (match el' with
       | some (_, sb, rb, ini) => if rb then [(sb, ini)] else []
       | none => [(entry, [])])
    let cells ← match exits with
      | [] => pure #[]
      | (e, _) :: rest =>
        if rest.any (·.1.size != e.size) then
          fail loc "not lowered yet: the branches of a conditional statement leave stacks of different heights (module lane)"
        else rest.foldlM (fun acc (e', _) => do
          let mut out := #[]
          for (a, b) in acc.toList.zip e'.toList do out := out.push (← joinCells hooks loc a b)
          pure out) e
    let initialized := start.uninit.filter fun c => exits.all (·.2.contains c)
    -- The end is reachable when some configuration falls through.
    modify fun s => { s with reachable := start.reachable && !exits.isEmpty
                             uninit := start.uninit.filter (· ∉ initialized) }
    return mk (.ifAnnotation c ⟨th', th.loc⟩ (el'.map (·.1))) cells
  | _ => offer

/-- One step of `check_instruction`: offer `i` to the lanes' check modes, else elaborate it
with `ei` and check it against the expected type. -/
def elabCheckedDescWith (cfg : Config) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr) (e : IValType) (i : Instr Loc) :
    ElabM TypedInstr := do
  let hooks := hooksOf cfg ei ec
  for ck in cfg.checked do
    if let some r ← ck hooks e i then return r
  let i' ← ei i
  checkWith hooks i.info (← one i') e
  return i'

mutual

/-- The fuel loop: the dispatcher at fuel `n`, failing when the fuel runs out. `elabAt` runs it
at a syntax-derived budget when its own fuel runs out. -/
def elabFuel (cfg : Config) : Nat → Instr Loc → ElabM TypedInstr
  | 0, i => fail i.info "elaboration: instructions nested too deeply"
  | n + 1, i => elabDescWith cfg (elabFuel cfg n) (elabCheckedFuel cfg n) i

/-- `check_instruction` in the fuel loop. -/
def elabCheckedFuel (cfg : Config) : Nat → IValType → Instr Loc → ElabM TypedInstr
  | 0, _, i => fail i.info "elaboration: instructions nested too deeply"
  | n + 1, e, i => elabCheckedDescWith cfg (elabFuel cfg n) (elabCheckedFuel cfg n) e i

end

mutual

/-- The dispatcher with explicit fuel. When the fuel runs out at `i`, it continues with the
fuel loop at `i`'s budget (`elabBudget`), instead of failing. -/
def elabAt (cfg : Config) : Nat → Instr Loc → ElabM TypedInstr
  | 0, i => elabFuel cfg (elabBudget i) i
  | n + 1, i => elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) i

/-- `check_instruction` with explicit fuel; at fuel `0`, the fuel loop at `i`'s budget. -/
def elabCheckedAt (cfg : Config) : Nat → IValType → Instr Loc → ElabM TypedInstr
  | 0, e, i => elabCheckedFuel cfg (elabBudget i) e i
  | n + 1, e, i => elabCheckedDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) e i

end

/-- Elaborate one instruction (`elabAt` from `dispatchFuel`; no nesting cap). -/
def elabWith (cfg : Config) (i : Instr Loc) : ElabM TypedInstr := elabAt cfg dispatchFuel i

/-- `check_instruction` (`elabCheckedAt` with `dispatchFuel`). -/
def elabCheckedWith (cfg : Config) (e : IValType) (i : Instr Loc) : ElabM TypedInstr :=
  elabCheckedAt cfg dispatchFuel e i

/-- The hooks of this dispatcher. -/
def mkHooks (cfg : Config) : Hooks := hooksOf cfg (elabWith cfg) (elabCheckedWith cfg)

/-- A statement sequence in a fresh scope, with this dispatcher (`seqWith`). -/
def elabSeqWith (cfg : Config) (body : List (Instr Loc)) :
    ElabM (List TypedInstr × Array Cell × Bool) :=
  seqWith (elabWith cfg) body

/-- A block, loop or `if` with omitted results that delivered none (the function end's
retag, `retagLastBlock`). -/
def divergentInferredBlock (i : TypedInstr) : Bool :=
  i.info.cells.isEmpty && match i.desc with
    | .block _ t _ | .loop _ t _ | .if_ _ t _ _ _ => t.params.isEmpty && t.results.isEmpty
    | _ => false

/-- Whether the function end gives its last statement the function's results
(`elabFuncWith`): the last statement is a block, `loop` or `if` with inferred results that
delivered none (`divergentInferredBlock`) and that does not fall through
(`lastFallsThrough` is false: its end is unreachable from its entry), the function has
exactly one result, and nothing else is on the stack (`retagEnd`). Upstream gives a
function body's trailing block the expected type only for a single result
(`block_contents`); with several results the block keeps the results it delivered, and
`fn () -> (i32, i32) { do { unreachable; } }` is rejected at the end. A block annotated
with several results delivers them and is not concerned. -/
def retagLastBlock (body : List TypedInstr) (stack : Array Cell) (lastFallsThrough : Bool)
    (rets : Array Cell) : Bool :=
  match body.reverse with
  | last :: _ => !lastFallsThrough && divergentInferredBlock last && rets.size == 1 &&
      retagEnd stack body
  | [] => false

/-- The body with its last statement typed with the function's results. -/
def retagLast (body : List TypedInstr) (rets : Array Cell) : List TypedInstr :=
  match body.reverse with
  | last :: rest => ((.mk last.desc ⟨rets, last.info.loc⟩ last.hints : TypedInstr) :: rest).reverse
  | [] => body

/-- Proof-facing production continuation after setup supplies scope and return cells. -/
def elabFuncWithBody (cfg : Config) (results : List ValType) (body : List (Instr Loc))
    (loc : Loc) (label : Option Label) (rets : Array Cell) : ElabM (List TypedInstr) := do
  -- The body's label (`fn f() -> t 'f: { … }`) is a branch target delivering the results.
  -- A single result is the expected type of a trailing construction or block.
  let single ← match results with
    | [r] => some <$> resolveValType loc r
    | _ => pure none
  let ((body', stack, reach), _) ← withLabel (label.map (·.desc)) (some rets) do
    (mkHooks cfg).elabSeqAt single body
  -- Whether the last statement falls through (its end reachable from its entry, a nested
  -- divergence inside it aside), as it left `State.reachable` (`seqWith`); read only when
  -- the frame is reachable, i.e. no stack-polymorphic instruction ran in it.
  let lastFallsThrough := (← get).reachable
  if reach then
    -- A block whose results were inferred, that is the last statement, and that does not
    -- fall through (it ends in `return`, `unreachable`, …) takes the function's results when
    -- nothing else is on the stack: WebAssembly still types its end, and upstream infers
    -- them from the context (`loop { return e; }` as the body's value is
    -- `loop (result i32)`).
    if retagLastBlock body' stack lastFallsThrough rets then
      pure (retagLast body' rets)
    else do
      unless stack.size == results.length do
        fail loc s!"the body leaves {stack.size} values, the function returns {results.length}"
      checkValues (mkHooks cfg) loc stack rets
      pure body'
  else do
    -- After a stack-polymorphic instruction: the values pushed after it match the results'
    -- suffix (`checkEnd`).
    checkEnd (mkHooks cfg) loc false stack rets
    pure body'
where
  /-- A block, loop or `if` with omitted results that delivered none
  (`divergentInferredBlock`). -/
  divergentInferred (i : TypedInstr) : Bool := divergentInferredBlock i


/-- Bind parameters, elaborate a function body in a fresh scope, and check its results. -/
def elabFuncWith (cfg : Config) (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) (label : Option Label := none) :
    ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  modify fun s => { s with returns := rets.toArray }
  elabFuncWithBody cfg results body loc label rets.toArray

/-- The public function is definitionally the factored setup plus body continuation. -/
theorem elabFuncWith_eq_factored (cfg : Config) (params : List (Option Ident × ValType))
    (results : List ValType) (body : List (Instr Loc)) (loc : Loc) (label : Option Label) :
    elabFuncWith cfg params results body loc label =
      (withScope do
        for (n, t) in params do
          if let some n := n then
            bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
        let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
        modify fun s => { s with returns := rets.toArray }
        elabFuncWithBody cfg results body loc label rets.toArray)
      := by
  rfl

/-- The end-of-body checks shared by the ordinary and forced function elaborators.
The ordinary path is factored through `elabFuncWithBody` above. -/
def finishFunc (cfg : Config) (loc : Loc) (results : List ValType) (rets : Array Cell)
    (body' : List TypedInstr) (stack : Array Cell) (reach : Bool) : ElabM (List TypedInstr) := do
  -- `elabFuncWith`'s end, with whether the last statement falls through read from the state.
  let lastFallsThrough := (← get).reachable
  if reach then
    if retagLastBlock body' stack lastFallsThrough rets then
      pure (retagLast body' rets)
    else do
      unless stack.size == results.length do
        fail loc s!"the body leaves {stack.size} values, the function returns {results.length}"
      checkValues (mkHooks cfg) loc stack rets
      pure body'
  else do
    checkEnd (mkHooks cfg) loc false stack rets
    pure body'

/-- Owner replay's elaboration of a body by one of Phase B's **forced** runs, which is
not lowered (`Config.replay`, `Lower.OwnerScopes.forced`). It elaborates the body as
`elabFuncWith` does; then only the finalization (`finishFunc`) may fail without failing
the run, because a forced run's path may be inconsistent and end with any stack, as
upstream types it. An error while elaborating the body is not caught: it is the run's,
and the lowering's, error. When the finalization fails, the state after the body is kept
(`tryCatch` restores it) and the body is returned without the end's typing. Every other
run uses `elabFuncWith`. -/
def elabFuncForced (cfg : Config) (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) (label : Option Label := none) :
    ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  modify fun s => { s with returns := rets.toArray }
  let single ← match results with
    | [r] => some <$> resolveValType loc r
    | _ => pure none
  let ((body', stack, reach), _) ← withLabel (label.map (·.desc)) (some rets.toArray) do
    (mkHooks cfg).elabSeqAt single body
  tryCatch (finishFunc cfg loc results rets.toArray body' stack reach) fun _ => pure body'

/-- Run an elaboration from an empty function state. -/
def run {α : Type} (env : ModuleEnv) (k : ElabM α) : Except Diag (α × Store) :=
  (k.run env |>.run {}).map fun (a, s) => (a, s.store)


end Silmaril.Wasm.Wax.Full.Elab
