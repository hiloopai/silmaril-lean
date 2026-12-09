module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

@[expose] public section

/-! # Lowering the handlers lane

The `TryTable`, `Try`, `TryCatch`, `Throw`, `ThrowRef`, `ContNew`, `ContBind`, `Suspend`,
`Resume`, `ResumeThrow`, `ResumeThrowRef` and `Switch` cases of `instruction_desc` in
`src/lib-conversion/to_wasm.ml`, with `on_clause`, `fresh_trycatch_labels` and
`labels_in_list`, and `Ast_utils.lower_trycatch` (`src/lib-wax/ast_utils.ml`) of
[ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

* Exceptions, legacy and new, keep their families. `tryTable` lowers to `try_table`;
  legacy `try_` lowers to the legacy `try … catch … catch_all`; `throw` and `throw_ref`
  lower to themselves. Each catch keeps its kind (`catch`, `catch_ref`, `catch_all`,
  `catch_all_ref`), its tag and its label.
* The structured `try { … } catch { t => { … } … }` has no Wasm instruction of its own.
  It lowers to a `try_table` whose catches branch to a ladder of blocks, one per arm.
  Arm `k`'s block has arm `k`'s entry types as its results, and the arm's body follows
  the block. A `join` block carrying the try's result encloses everything, and normal
  completion of the try body branches to it. The `join` block takes the try's own label
  when it has one. Otherwise, and for the arm blocks, fresh readable labels (`catch`,
  `catch_1`, …, `join`) are chosen to avoid every enclosing label and every label
  defined inside the try (`freshTryLabels`).
* Stack switching instructions lower one to one: operands in order, then the
  instruction with its type and tag immediates and its `on` clauses. `on t -> 'l` keeps
  `t` and `'l`, and `on t -> switch` keeps `t`.
* A label is lowered as upstream's `label ret` does, through the control lane's branch
  context (`LState.retLabel`, `LState.labels`, `inside`). A branch to the function's own
  result label is emitted as its numeric depth; any other label keeps its name.

The dispatcher passes its recursive callback in `Hooks`; `lower?` is `some` exactly for the
lane's instructions. An `on` node never reaches the lowering, because the elaborator folds
it into the resume it wraps.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Handlers

open Target

/-- The control lane's `labelIdx` as a pure function of the state: a branch to the
function body's label is its depth, any other label keeps its name. -/
def labelOf (st : LState) (l : Label) : TIdx :=
  match st.retLabel with
  | some (r, d) => if r == l.desc then .num d else .id l.desc
  | none => .id l.desc

/-- `catch` immediates. -/
def lowerCatch (remap : String → String) (lbl : Label → TIdx) : Catch → Target.Catch Spelling.text
  | .catch t l => .catch (index remap t) (lbl l)
  | .catchRef t l => .catchRef (index remap t) (lbl l)
  | .catchAll l => .catchAll (lbl l)
  | .catchAllRef l => .catchAllRef (lbl l)

/-- `on_clause`. -/
def lowerOn (remap : String → String) (lbl : Label → TIdx) : OnClause → Target.OnClause Spelling.text
  | .onLabel t l => .onLabel (index remap t) (lbl l)
  | .onSwitch t => .onSwitch (index remap t)

/-- `labels_in_list`: every block label defined anywhere in `l`. -/
partial def labelsWithin {ι : Type} (l : List (Instr ι)) : List String :=
  l.flatMap go
where
  opt : Option (Instr ι) → List String
    | some i => go i
    | none => []
  lbl : Option Label → List String
    | some l => [l.desc]
    | none => []
  go (i : Instr ι) : List String :=
    match i.desc with
    | .block l _ b | .loop l _ b | .tryTable l _ _ b => lbl l ++ b.desc.flatMap go
    | .while_ l c s b => lbl l ++ go c ++ opt s ++ b.desc.flatMap go
    | .if_ l _ c t e => lbl l ++ go c ++ t.desc.flatMap go ++ ((e.map (·.desc)).getD []).flatMap go
    | .try_ l _ b cs ca =>
      lbl l ++ b.desc.flatMap go ++ cs.flatMap (·.2.desc.flatMap go) ++ ((ca.map (·.desc)).getD []).flatMap go
    | .tryCatch l _ b arms =>
      lbl l ++ b.desc.flatMap go ++ arms.flatMap fun | .mk _ _ _ ab => ab.desc.flatMap go
    | .dispatch ix _ _ arms => go ix ++ arms.flatMap fun (l, b) => l.desc :: b.desc.flatMap go
    | .match_ s arms d => go s ++ arms.flatMap (·.2.desc.flatMap go) ++ d.desc.flatMap go
    | .ifAnnotation _ t e => t.desc.flatMap go ++ ((e.map (·.desc)).getD []).flatMap go
    | .call a l | .tailCall a l => go a ++ l.flatMap go
    | .struct _ fs => fs.flatMap (opt ·.2)
    | .structDesc d fs => fs.flatMap (opt ·.2) ++ go d
    | .set _ _ e | .tee _ e | .labelled _ e | .cast e _ | .test e _ | .nonNull e
    | .structGet e _ | .getDescriptor e | .structDefaultDesc e | .arrayDefault _ e
    | .unOp _ e | .throwRef e | .contNew _ e | .brIf _ e | .on e _ | .brTable _ e
    | .brOnNull _ e | .brOnNonNull _ e | .brOnCast _ _ e | .brOnCastFail _ _ e => go e
    | .castDesc a _ b | .brOnCastDescEq _ _ a b | .brOnCastDescEqFail _ _ a b
    | .structSet a _ b | .array _ a b | .arraySegment _ _ a b | .arrayGet a b
    | .binOp _ a b => go a ++ go b
    | .arraySet a b c | .select a b c => go a ++ go b ++ go c
    | .arrayFixed _ l | .contBind _ _ l | .suspend _ l | .resume _ _ l | .resumeThrow _ _ _ l
    | .resumeThrowRef _ _ l | .switch _ _ l | .throw _ l | .sequence l => l.flatMap go
    | .let_ _ e | .return_ e | .br _ e => opt e
    | _ => []

/-- The `k`-th name tried for a fresh label: `base`, then `base1`, `base2`, … -/
def candidate (base : String) (k : Nat) : String :=
  if k = 0 then base else base ++ toString k

/-- The first candidate not in `used`, trying `fuel` of them. Upstream's search is
unbounded; `used.length + 1` candidates always contain a fresh one, and
`freshTryLabels` uses that fuel. -/
def pickFresh (used : List String) (base : String) : Nat → Nat → Option String
  | 0, _ => none
  | fuel + 1, k =>
    let n := candidate base k
    if n ∈ used then pickFresh used base fuel (k + 1) else some n

/-- Fresh names for the arm blocks, each added to `used` once chosen. -/
def freshArms (base : Nat → String) : List String → Nat → Nat → Option (List String × List String)
  | used, _, 0 => some ([], used)
  | used, i, n + 1 => do
    let name ← pickFresh used (base i) (used.length + 1) 0
    let (rest, used') ← freshArms base (name :: used) (i + 1) n
    return (name :: rest, used')

/-- The arm-block base names: `catch`, then `catch_1`, `catch_2`, … -/
def armBase (i : Nat) : String := if i = 0 then "catch" else s!"catch_{i}"

/-- `fresh_trycatch_labels`: `n` arm labels and a `join` label, distinct from each other
and from `avoid`. -/
def freshTryLabels (avoid : List String) (n : Nat) : Option (List String × String) := do
  let (arms, used) ← freshArms armBase avoid 0 n
  let join ← pickFresh used "join" (used.length + 1) 0
  return (arms, join)

/-- The no-result function type of a block entered with nothing on the stack. -/
def resultsOnly (rs : List ValType) : FuncType := ⟨[], rs⟩

section
variable (h : LowerHooks)

/-- A block body inside a construct labelled `l` (the control lane's `inside`). -/
def lowerBody (l : Option Label) (body : List TypedInstr) : LowerM (List TInstr) :=
  inside (l.map (·.desc)) do return (← body.mapM h.lowerInstr).flatten

def lowerOps (ops : List TypedInstr) : LowerM (List TInstr) := do
  return (← ops.mapM h.lowerInstr).flatten

def labelFn : LowerM (Label → TIdx) := do return labelOf (← get)

/-- The block ladder of a structured `try`, from the outermost arm block in: arm block
`k` holds the ladder of the arms before it, and arm `k`'s body follows the block. The
innermost holds the `try_table` and the branch to `join`. -/
def ladder (core : LowerM (List TInstr)) :
    List (TryCatchArm Annot × Ident) → LowerM (List TInstr)
  | [] => core
  | (.mk _ _ types b, l) :: rest => do
    let remap := (← read).info.remap
    let inner ← inside (some l.desc) (ladder core rest)
    let code ← (b.desc.mapM h.lowerInstr)
    return [.block (some l.desc) (blockType remap (resultsOnly types)) inner] ++ code.flatten

/-- `lower_trycatch`: the structured `try` as a `try_table` and a block ladder. -/
def lowerTryCatch (i : TypedInstr) (label : Option Label) (typ : FuncType) (body : List TypedInstr)
    (arms : List (TryCatchArm Annot)) : LowerM (List TInstr) := do
  let remap := (← read).info.remap
  -- The declared result, or the one the typer inferred (`trycatch_inference`).
  let bt ← blockTypeOf typ i
  let armBodies := arms.map fun | .mk _ _ _ b => b.desc
  let avoid := label.toList.map (·.desc) ++ labelsWithin (body ++ armBodies.flatten)
  let (armNames, joinName) ← match freshTryLabels (avoid ++ (← get).labels) arms.length with
    | some r => pure r
    | none => throw "no fresh label for a structured try"
  let join : Ident := label.getD ⟨joinName, ⟨0, 0⟩⟩
  let armLabels : List Ident := armNames.map (⟨·, ⟨0, 0⟩⟩)
  let catches := (arms.zip armLabels).map fun
    | (.mk (some t) false _ _, l) => Catch.catch t l
    | (.mk (some t) true _ _, l) => .catchRef t l
    | (.mk none false _ _, l) => .catchAll l
    | (.mk none true _ _, l) => .catchAllRef l
  let core : LowerM (List TInstr) := do
    let lbl ← labelFn
    let tbody ← lowerBody h none body
    return [.tryTable none bt (catches.map (lowerCatch remap lbl)) tbody,
      .br (lbl join)]
  let inner ← inside (some join.desc) (ladder h core (arms.zip armLabels).reverse)
  return [.block (some join.desc) bt inner]

/-- The handlers lane of the lowering: `some` for the instructions it owns. -/
def lower? (i : TypedInstr) : Option (LowerM (List TInstr)) :=
  match i.desc with
  | .tryTable label typ catches blk => some do
    let remap := (← read).info.remap
    let lbl ← labelFn
    let body ← lowerBody h label blk.desc
    return [.tryTable (label.map (·.desc)) (← blockTypeOf typ i)
      (catches.map (lowerCatch remap lbl)) body]
  | .try_ label typ blk catches catchAll => some do
    let remap := (← read).info.remap
    let body ← lowerBody h label blk.desc
    let catches' ← catches.mapM fun (t, b) => do return (index remap t, ← lowerBody h label b.desc)
    let catchAll' ← catchAll.mapM fun b => lowerBody h label b.desc
    return [.try (label.map (·.desc)) (← blockTypeOf typ i) body catches' catchAll']
  | .tryCatch label typ blk arms => some (lowerTryCatch h i label typ blk.desc arms)
  | .throw tag args => some do
    return (← lowerOps h args) ++ [.throw (index (← read).info.remap tag)]
  | .throwRef v => some do return (← h.lowerInstr v) ++ [.throwRef]
  | .contNew ct f => some do return (← h.lowerInstr f) ++ [.contNew (index (← read).info.remap ct)]
  | .contBind src dst args => some do
    let remap := (← read).info.remap
    return (← lowerOps h args) ++ [.contBind (index remap src) (index remap dst)]
  | .suspend tag args => some do
    return (← lowerOps h args) ++ [.suspend (index (← read).info.remap tag)]
  | .resume ct hs args => some do
    let remap := (← read).info.remap
    let lbl ← labelFn
    return (← lowerOps h args) ++ [.resume (index remap ct) (hs.map (lowerOn remap lbl))]
  | .resumeThrow ct tag hs args => some do
    let remap := (← read).info.remap
    let lbl ← labelFn
    return (← lowerOps h args) ++
      [.resumeThrow (index remap ct) (index remap tag) (hs.map (lowerOn remap lbl))]
  | .resumeThrowRef ct hs args => some do
    let remap := (← read).info.remap
    let lbl ← labelFn
    return (← lowerOps h args) ++ [.resumeThrowRef (index remap ct) (hs.map (lowerOn remap lbl))]
  | .switch ct tag args => some do
    let remap := (← read).info.remap
    return (← lowerOps h args) ++ [.switch (index remap ct) (index remap tag)]
  | .on .. => some (throw "an `on` clause reached the lowering unfolded")
  | _ => none

end

/-! ## Reading immediates back

Used to state that the immediate mapping loses nothing but source locations
(`Lower.Handlers.Thms`). -/

/-- A name read back from a symbolic index, at no location. -/
def readId : TIdx → Option Ident
  | .id s => some ⟨s, ⟨0, 0⟩⟩
  | .num _ => none

def readCatch : Target.Catch Spelling.text → Option Catch
  | .catch t l => return .catch (← readId t) (← readId l)
  | .catchRef t l => return .catchRef (← readId t) (← readId l)
  | .catchAll l => return .catchAll (← readId l)
  | .catchAllRef l => return .catchAllRef (← readId l)

def readOn : Target.OnClause Spelling.text → Option OnClause
  | .onLabel t l => return .onLabel (← readId t) (← readId l)
  | .onSwitch t => return .onSwitch (← readId t)

/-- An identifier with its location dropped. -/
def eraseId (x : Ident) : Ident := ⟨x.desc, ⟨0, 0⟩⟩

def eraseCatch : Catch → Catch
  | .catch t l => .catch (eraseId t) (eraseId l)
  | .catchRef t l => .catchRef (eraseId t) (eraseId l)
  | .catchAll l => .catchAll (eraseId l)
  | .catchAllRef l => .catchAllRef (eraseId l)

def eraseOn : OnClause → OnClause
  | .onLabel t l => .onLabel (eraseId t) (eraseId l)
  | .onSwitch t => .onSwitch (eraseId t)

/-- The handlers lane of the lowering. -/
def lane : LowerLane where
  name := "handlers"
  run h i := match lower? h i with
    | some k => some <$> k
    | none => pure none

end Silmaril.Wasm.Wax.Full.Lower.Handlers
