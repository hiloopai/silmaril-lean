module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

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
-/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- The fuel of the dispatcher: a bound on instruction nesting depth. The dispatcher is a
total function of its fuel (`elabAt`), so that it can be reasoned about; the bound is far
beyond any nesting the stack allows. -/
def dispatchFuel : Nat := 100000

/-- The hooks a lane receives, from the dispatcher's recursion: `ei` elaborates an
instruction, `ec` elaborates one in check position. -/
def hooksOf (cfg : Config) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr) : Hooks :=
  { elabInstr := ei, elabSeq := fun body => seqWith ei body, refs := cfg.refs
    elabChecked := ec
    elabSeqAt := fun r body => seqWith ei body (r.map (·, ec))
    elabSeqFrom := fun entry r body => seqWith ei body (r.map (·, ec)) (initial := entry) }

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
  | .cast v typ => do
    -- A lane may own a conversion of its own forms (the memory lane's narrow atomic
    -- loads, the gc lane's reference casts); otherwise it is numeric.
    for l in cfg.lanes do
      if let some r ← l.run hooks i then return r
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
    let is' ← is.mapM (ei)
    return mk (.sequence is') (is'.foldl (fun acc j => acc ++ j.info.cells) #[])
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

/-- The dispatcher with explicit fuel. -/
def elabAt (cfg : Config) : Nat → Instr Loc → ElabM TypedInstr
  | 0, i => fail i.info "elaboration: instructions nested too deeply"
  | n + 1, i => elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) i

/-- `check_instruction` with explicit fuel. -/
def elabCheckedAt (cfg : Config) : Nat → IValType → Instr Loc → ElabM TypedInstr
  | 0, _, i => fail i.info "elaboration: instructions nested too deeply"
  | n + 1, e, i => elabCheckedDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) e i

end

/-- Elaborate one instruction (`elabAt` with `dispatchFuel`). -/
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

/-- A function: bind the named parameters, elaborate the statements in a fresh scope,
and check the values they leave against the results. -/
def elabFuncWith (cfg : Config) (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) (label : Option Label := none) :
    ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  modify fun s => { s with returns := rets.toArray }
  -- The body's label (`fn f() -> t 'f: { … }`) is a branch target delivering the results.
  -- A single result is the expected type of a trailing construction or block.
  let single ← match results with
    | [r] => some <$> resolveValType loc r
    | _ => pure none
  let ((body', stack, reach), _) ← withLabel (label.map (·.desc)) (some rets.toArray) do
    (mkHooks cfg).elabSeqAt single body
  if reach then
    unless stack.size == results.length do
      fail loc s!"the body leaves {stack.size} values, the function returns {results.length}"
    checkValues (mkHooks cfg) loc stack rets.toArray
    return body'
  -- The end is unreachable. If the last statement is a block whose results were inferred
  -- and that no branch leaves (it ends in `return`, `unreachable`, …), WebAssembly still
  -- types its end: it takes the function's results, as upstream infers them from the
  -- context (`loop { return e; }` as the body's value is `loop (result i32)`).
  match body'.reverse with
  | last :: rest =>
    if divergentInferred last && !rets.isEmpty then
      let typed : TypedInstr := .mk last.desc ⟨rets.toArray, last.info.loc⟩ last.hints
      return (typed :: rest).reverse
    else return body'
  | [] => return body'
where
  /-- A block, loop or `if` with omitted results that delivered none. -/
  divergentInferred (i : TypedInstr) : Bool :=
    i.info.cells.isEmpty && match i.desc with
      | .block _ t _ | .loop _ t _ | .if_ _ t _ _ _ => t.params.isEmpty && t.results.isEmpty
      | _ => false

/-- Run an elaboration from an empty function state. -/
def run {α : Type} (env : ModuleEnv) (k : ElabM α) : Except Diag (α × Store) :=
  (k.run env |>.run {}).map fun (a, s) => (a, s.store)


end Silmaril.Wasm.Wax.Full.Elab
