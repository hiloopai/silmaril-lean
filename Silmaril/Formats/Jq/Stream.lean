module

public import Silmaril.Formats.Jq.Defs

/-!
# Shared-cursor `input`/`inputs` stream-pull evaluator (`Silmaril.Formats.Jq.Stream`)

Adds a pure cursor-threading evaluator (`evalStream`, `runCompiledStream`, `runStream`,
`runStreamLoop`) for `jq` 1.8.1's `input` and `inputs` builtins without altering the
existing pure per-value `eval` seam in `Silmaril.Formats.Jq.Defs` and without importing
`Silmaril.Cli`.

## Semantics (cross-checked against pinned `jq-1.8.1`)

- **Shared cursor (`InputStream V`)**: one cursor `List (StreamItem V)` is threaded
  sequentially through `,`, `|`, binary operators (`input + input`), array/object
  constructors (`{a: input, b: input}`), `if`, `try`/`catch`, `?`, `as`, `reduce`,
  `foreach`, `label`/`break`, and user `def` invocations. Never a local copy per branch.
- **`input`**: pops one item from the shared cursor.
  - `.value x :: rest` → `Outcome.pure x`, remaining `rest`.
  - `.parseError msg :: rest` → `Outcome.fail (.inputParseError msg)`, remaining `rest`.
  - `[]` (EOF) → `Outcome.fail .inputEof` (renders `"break"`, matching `jq` 1.8.1), remaining `[]`.
- **`inputs`**:
  - Inside `inputs | rhs`: pulls lazily one item at a time so early termination
    (e.g., `label $out | inputs | if . > 2 then break $out else . end`) leaves unpulled
    items in the shared cursor for subsequent `input` pulls.
  - Elsewhere (e.g., `[inputs]`, `reduce inputs as $x ...`, `try inputs catch .`):
    pulls remaining `.value` items until EOF or the first `.parseError` (preserving values
    pulled before the error and leaving items after the error in `rest`).
- **CLI bridge seam**: `runCompiledStream` maps directly to
  `Silmaril.Cli.Jq.JsonCodec.QueryEngine.runFilterStream` by converting
  `InputEvent Lean.Json ↔ StreamItem Lean.Json`.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Formats.Jq.Stream

open Silmaril.Formats.Jq

/-! ## Stream cursor & outcome types -/

/-- One event in the shared `jq` input stream (mirrors `Cli.Jq.InputEvent` without
creating a `Formats → Cli` dependency). -/
inductive StreamItem (V : Type) where
  | value (v : V)
  | parseError (msg : String)
deriving DecidableEq, BEq, Repr

/-- Shared input cursor: remaining unconsumed input events. -/
abbrev InputStream (V : Type) := List (StreamItem V)

/-- Result of evaluating a `jq` filter with a shared input cursor: ordered outputs +
optional terminating error, together with the remaining unconsumed cursor. -/
structure StreamOutcome (V : Type) where
  outcome : Outcome V := Outcome.empty
  rest : InputStream V := []
deriving BEq, Repr, Inhabited

namespace StreamOutcome

def ok {V : Type} (xs : List V) (s : InputStream V) : StreamOutcome V :=
  { outcome := Outcome.ok xs, rest := s }

def pure {V : Type} (x : V) (s : InputStream V) : StreamOutcome V :=
  { outcome := Outcome.pure x, rest := s }

def empty {V : Type} (s : InputStream V) : StreamOutcome V :=
  { outcome := Outcome.empty, rest := s }

def fail {V : Type} (e : EvalError) (s : InputStream V) : StreamOutcome V :=
  { outcome := Outcome.fail e, rest := s }

def lift {V : Type} (o : Outcome V) (s : InputStream V) : StreamOutcome V :=
  { outcome := o, rest := s }

/-- Sequential comma composition threading the shared cursor: if `a` failed, stops with
`a`'s outputs, error, and cursor; otherwise runs `next a.rest`. -/
def append {V : Type} (a : StreamOutcome V) (next : InputStream V → StreamOutcome V) :
    StreamOutcome V :=
  match a.outcome.error? with
  | some _ => a
  | none =>
    let b := next a.rest
    { outcome := a.outcome.append b.outcome, rest := b.rest }

/-- Thread the shared cursor sequentially through a list of inputs `xs`. -/
def flatMapList {U V : Type} (f : U → InputStream V → StreamOutcome V) :
    List U → InputStream V → StreamOutcome V
  | [], s => { outcome := Outcome.empty, rest := s }
  | x :: xs, s =>
    let r := f x s
    match r.outcome.error? with
    | some _ => r
    | none =>
      let tail := flatMapList f xs r.rest
      { outcome := r.outcome.append tail.outcome, rest := tail.rest }

/-- Pipe composition threading the shared cursor: runs `f` sequentially on every output of
`a` starting from `a.rest`, preserving `a.outcome.error?` if all `f` calls succeed. -/
def bind {V : Type} (a : StreamOutcome V) (f : V → InputStream V → StreamOutcome V) :
    StreamOutcome V :=
  let res := flatMapList f a.outcome.outputs a.rest
  match res.outcome.error? with
  | some _ => res
  | none =>
    { outcome := { outputs := res.outcome.outputs, error? := a.outcome.error? },
      rest := res.rest }

/-- Suppress any terminating error while keeping outputs emitted before it and the cursor
position reached (`e?`). -/
def suppressError {V : Type} (a : StreamOutcome V) : StreamOutcome V :=
  { outcome := a.outcome.suppressError, rest := a.rest }

end StreamOutcome

/-! ## Primitive cursor pull operations -/

/-- Pull one item from the shared cursor (`input`). -/
def pullOne {V : Type} : InputStream V → StreamOutcome V
  | [] => StreamOutcome.fail .inputEof []
  | .value x :: rest => StreamOutcome.pure x rest
  | .parseError msg :: rest => StreamOutcome.fail (.inputParseError msg) rest

/-- Pull remaining `.value` items from the shared cursor until EOF or the first `.parseError`
(`inputs`), preserving values pulled before a parse error and leaving items after it unconsumed. -/
def pullAll {V : Type} : InputStream V → StreamOutcome V
  | [] => StreamOutcome.empty []
  | .value x :: rest =>
    let tail := pullAll rest
    { outcome := (Outcome.pure x).append tail.outcome, rest := tail.rest }
  | .parseError msg :: rest => StreamOutcome.fail (.inputParseError msg) rest

/-- Lazy 1-by-1 pull for `inputs | rhs`: pulls one item at a time and feeds it to `step`,
stopping immediately on any error or `break $label` so unpulled items remain in `rest`.
Bounded by `s.length` steps (each step consumes at least one item). -/
def pipeInputsLazy {V : Type} (step : V → InputStream V → StreamOutcome V)
    (s : InputStream V) : StreamOutcome V :=
  go s.length s
where
  go : Nat → InputStream V → StreamOutcome V
    | 0, rem => StreamOutcome.empty rem
    | _ + 1, [] => StreamOutcome.empty []
    | _ + 1, .parseError msg :: rest => StreamOutcome.fail (.inputParseError msg) rest
    | fuel + 1, .value x :: rest =>
      let r := step x rest
      match r.outcome.error? with
      | some _ => r
      | none =>
        let tail := go fuel r.rest
        { outcome := r.outcome.append tail.outcome, rest := tail.rest }

/-! ## Stream-threading loop helpers (`reduce`, `foreach`, `applyPipeUpdates`) -/

def runReduceEnvsStream {V : Type} [JsonCarrier V]
    (runUpdate : Env V → V → InputStream V → StreamOutcome V) :
    List (Env V) → V → InputStream V → StreamOutcome V
  | [], acc, s => StreamOutcome.pure acc s
  | env' :: envs, acc, s =>
    let uRes := runUpdate env' acc s
    match uRes.outcome.error? with
    | some e => StreamOutcome.fail e uRes.rest
    | none =>
      let acc' := uRes.outcome.outputs.getLast?.getD JsonCarrier.mkNull
      runReduceEnvsStream runUpdate envs acc' uRes.rest

def runReduceLoopStream {V : Type} [JsonCarrier V]
    (matchPat : V → Outcome (Env V))
    (runUpdate : Env V → V → InputStream V → StreamOutcome V) :
    List V → V → InputStream V → StreamOutcome V
  | [], acc, s => StreamOutcome.pure acc s
  | u :: rest, acc, s =>
    let pRes := matchPat u
    match pRes.error? with
    | some e => StreamOutcome.fail e s
    | none =>
      (runReduceEnvsStream runUpdate pRes.outputs acc s).bind fun acc' s' =>
        runReduceLoopStream matchPat runUpdate rest acc' s'

def runForeachEnvsStream {V : Type} [JsonCarrier V]
    (runUpdate : Env V → V → InputStream V → StreamOutcome V)
    (runExtract : Env V → V → InputStream V → StreamOutcome V) :
    List (Env V) → V → InputStream V → StreamOutcome V × V
  | [], acc, s => (StreamOutcome.empty s, acc)
  | env' :: envs, acc, s =>
    let uRes := runUpdate env' acc s
    let emitted := StreamOutcome.flatMapList (runExtract env') uRes.outcome.outputs uRes.rest
    match emitted.outcome.error? with
    | some e => ({ outcome := { outputs := emitted.outcome.outputs, error? := some e },
                   rest := emitted.rest }, acc)
    | none =>
      match uRes.outcome.error? with
      | some e => ({ outcome := { outputs := emitted.outcome.outputs, error? := some e },
                     rest := emitted.rest }, acc)
      | none =>
        let acc' := uRes.outcome.outputs.getLast?.getD JsonCarrier.mkNull
        let (more, accFinal) := runForeachEnvsStream runUpdate runExtract envs acc' emitted.rest
        ({ outcome := emitted.outcome.append more.outcome, rest := more.rest }, accFinal)

def runForeachLoopStream {V : Type} [JsonCarrier V]
    (matchPat : V → Outcome (Env V))
    (runUpdate : Env V → V → InputStream V → StreamOutcome V)
    (runExtract : Env V → V → InputStream V → StreamOutcome V) :
    List V → V → InputStream V → StreamOutcome V
  | [], _, s => StreamOutcome.empty s
  | u :: rest, acc, s =>
    let pRes := matchPat u
    match pRes.error? with
    | some e => StreamOutcome.fail e s
    | none =>
      let (stepOut, acc') := runForeachEnvsStream runUpdate runExtract pRes.outputs acc s
      stepOut.append (runForeachLoopStream matchPat runUpdate runExtract rest acc')

def applyPipeUpdatesStream {V : Type} [JsonCarrier V]
    (runRhs : V → InputStream V → StreamOutcome V) :
    V → List JqPath → List JqPath → InputStream V → StreamOutcome V
  | doc, [], toDelete, s => StreamOutcome.lift (delPaths doc toDelete) s
  | doc, p :: rest, toDelete, s =>
    match getPath doc p with
    | { outputs := _, error? := some e } => StreamOutcome.fail e s
    | { outputs := [], error? := none } => applyPipeUpdatesStream runRhs doc rest toDelete s
    | { outputs := cur :: _, error? := none } =>
      let rhsRes := runRhs cur s
      match rhsRes.outcome.error? with
      | some e => StreamOutcome.fail e rhsRes.rest
      | none =>
        match rhsRes.outcome.outputs with
        | [] => applyPipeUpdatesStream runRhs doc rest (p :: toDelete) rhsRes.rest
        | newVal :: _ =>
          match setPath doc p newVal with
          | { outputs := doc' :: _, error? := none } =>
            applyPipeUpdatesStream runRhs doc' rest toDelete rhsRes.rest
          | { outputs := _, error? := some e } => StreamOutcome.fail e rhsRes.rest
          | { outputs := [], error? := none } => StreamOutcome.empty rhsRes.rest

/-- Thread `InputStream V` through a list of values producing `Outcome (Env V)`. -/
def flatMapEnvStream {V : Type} (f : V → InputStream V → Outcome (Env V) × InputStream V) :
    List V → InputStream V → Outcome (Env V) × InputStream V
  | [], s => (Outcome.empty, s)
  | u :: us, s =>
    let (r1, s1) := f u s
    match r1.error? with
    | some _ => (r1, s1)
    | none =>
      let (r2, s2) := flatMapEnvStream f us s1
      (r1.append r2, s2)

/-- Feed each bound `Env V` into a stream-aware continuation `f`. -/
def bindEnvStream {V : Type} (res : Outcome (Env V) × InputStream V)
    (f : Env V → InputStream V → StreamOutcome V) : StreamOutcome V :=
  let r := StreamOutcome.flatMapList f res.1.outputs res.2
  match r.outcome.error? with
  | some _ => r
  | none => { outcome := { outputs := r.outcome.outputs, error? := res.1.error? }, rest := r.rest }

/-! ## Main stream-aware evaluator (`evalStreamWith`, `evalStreamFuel`, `evalStream`) -/

mutual
  /-- Evaluate a `jq` `Expr` threading the shared `InputStream V` cursor, delegating
  user-defined `def` filter invocations to `invokeFn`. Structurally recursive on `Expr`. -/
  def evalStreamWith {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → InputStream V → StreamOutcome V)
      (env : Env V) : Expr → V → InputStream V → StreamOutcome V
    | .identity, v, s => StreamOutcome.pure v s
    | .lit l, _, s => StreamOutcome.pure (evalLiteral l) s
    | .empty, _, s => StreamOutcome.empty s
    | .var name, _, s =>
      match env.lookup? name with
      | some val => StreamOutcome.pure val s
      | none => StreamOutcome.fail (.unboundVar name) s
    | .bind valExpr [.var name] body, v, s =>
      (evalStreamWith invokeFn env valExpr v s).bind fun u s' =>
        evalStreamWith invokeFn (env.bind name u) body v s'
    | .bind valExpr pats body, v, s =>
      (evalStreamWith invokeFn env valExpr v s).bind fun u s' =>
        let nullDefaults := (boundVarsList pats).map fun n => (n, JsonCarrier.mkNull)
        let patRes := evalAltPatternsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val)
          env v pats u
        let r := StreamOutcome.flatMapList
          (fun bs s'' => evalStreamWith invokeFn ((env.extend nullDefaults).extend bs) body v s'')
          patRes.outputs s'
        match r.outcome.error? with
        | some _ => r
        | none =>
          { outcome := { outputs := r.outcome.outputs, error? := patRes.error? }, rest := r.rest }
    | .reduce source [.var name] init update, v, s =>
      (evalStreamWith invokeFn env init v s).bind fun acc0 s1 =>
        let srcRes := evalStreamWith invokeFn env source v s1
        match srcRes.outcome.error? with
        | some e => StreamOutcome.fail e srcRes.rest
        | none =>
          runReduceLoopStream (fun u => Outcome.pure (env.bind name u))
            (fun env' acc s' => evalStreamWith invokeFn env' update acc s')
            srcRes.outcome.outputs acc0 srcRes.rest
    | .reduce source pats init update, v, s =>
      (evalStreamWith invokeFn env init v s).bind fun acc0 s1 =>
        let srcRes := evalStreamWith invokeFn env source v s1
        match srcRes.outcome.error? with
        | some e => StreamOutcome.fail e srcRes.rest
        | none =>
          let nullDefaults := (boundVarsList pats).map fun n => (n, JsonCarrier.mkNull)
          let matchPat := fun u =>
            (evalAltPatternsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val)
              env v pats u).bind fun bs =>
              Outcome.pure ((env.extend nullDefaults).extend bs)
          runReduceLoopStream matchPat
            (fun env' acc s' => evalStreamWith invokeFn env' update acc s')
            srcRes.outcome.outputs acc0 srcRes.rest
    | .foreach source [.var name] init update none, v, s =>
      (evalStreamWith invokeFn env init v s).bind fun acc0 s1 =>
        let srcRes := evalStreamWith invokeFn env source v s1
        match srcRes.outcome.error? with
        | some e => StreamOutcome.fail e srcRes.rest
        | none =>
          runForeachLoopStream (fun u => Outcome.pure (env.bind name u))
            (fun env' acc s' => evalStreamWith invokeFn env' update acc s')
            (fun _ acc' s' => StreamOutcome.pure acc' s')
            srcRes.outcome.outputs acc0 srcRes.rest
    | .foreach source pats init update none, v, s =>
      (evalStreamWith invokeFn env init v s).bind fun acc0 s1 =>
        let srcRes := evalStreamWith invokeFn env source v s1
        match srcRes.outcome.error? with
        | some e => StreamOutcome.fail e srcRes.rest
        | none =>
          let nullDefaults := (boundVarsList pats).map fun n => (n, JsonCarrier.mkNull)
          let matchPat := fun u =>
            (evalAltPatternsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val)
              env v pats u).bind fun bs =>
              Outcome.pure ((env.extend nullDefaults).extend bs)
          runForeachLoopStream matchPat
            (fun env' acc s' => evalStreamWith invokeFn env' update acc s')
            (fun _ acc' s' => StreamOutcome.pure acc' s')
            srcRes.outcome.outputs acc0 srcRes.rest
    | .foreach source [.var name] init update (some extract), v, s =>
      (evalStreamWith invokeFn env init v s).bind fun acc0 s1 =>
        let srcRes := evalStreamWith invokeFn env source v s1
        match srcRes.outcome.error? with
        | some e => StreamOutcome.fail e srcRes.rest
        | none =>
          runForeachLoopStream (fun u => Outcome.pure (env.bind name u))
            (fun env' acc s' => evalStreamWith invokeFn env' update acc s')
            (fun env' acc' s' => evalStreamWith invokeFn env' extract acc' s')
            srcRes.outcome.outputs acc0 srcRes.rest
    | .foreach source pats init update (some extract), v, s =>
      (evalStreamWith invokeFn env init v s).bind fun acc0 s1 =>
        let srcRes := evalStreamWith invokeFn env source v s1
        match srcRes.outcome.error? with
        | some e => StreamOutcome.fail e srcRes.rest
        | none =>
          let nullDefaults := (boundVarsList pats).map fun n => (n, JsonCarrier.mkNull)
          let matchPat := fun u =>
            (evalAltPatternsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val)
              env v pats u).bind fun bs =>
              Outcome.pure ((env.extend nullDefaults).extend bs)
          runForeachLoopStream matchPat
            (fun env' acc s' => evalStreamWith invokeFn env' update acc s')
            (fun env' acc' s' => evalStreamWith invokeFn env' extract acc' s')
            srcRes.outcome.outputs acc0 srcRes.rest
    | .defFunc name params body rest, v, s =>
      evalStreamWith invokeFn (env.bindFunc name params body) rest v s
    | .breakLabel name, _, s =>
      StreamOutcome.fail (.breakLabel name) s
    | .label name body, v, s =>
      let res := evalStreamWith invokeFn env body v s
      match res.outcome.error? with
      | some (.breakLabel bname) =>
        if bname == name then StreamOutcome.ok res.outcome.outputs res.rest else res
      | _ => res
    | .update op lhs rhs, v, s =>
      let pathRes :=
        evalPathsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env lhs v
      match pathRes.error? with
      | some e => StreamOutcome.fail e s
      | none =>
        let paths := pathRes.outputs.map Prod.fst
        match op with
        | .pipe =>
          applyPipeUpdatesStream (fun cur s' => evalStreamWith invokeFn env rhs cur s') v paths [] s
        | .set =>
          (evalStreamWith invokeFn env rhs v s).bind fun newVal s' =>
            StreamOutcome.lift (applySetPaths v paths newVal) s'
        | .add =>
          (evalStreamWith invokeFn env rhs v s).bind fun rv s' =>
            StreamOutcome.lift (applyBinUpdatePaths .add v paths rv) s'
        | .sub =>
          (evalStreamWith invokeFn env rhs v s).bind fun rv s' =>
            StreamOutcome.lift (applyBinUpdatePaths .sub v paths rv) s'
        | .mul =>
          (evalStreamWith invokeFn env rhs v s).bind fun rv s' =>
            StreamOutcome.lift (applyBinUpdatePaths .mul v paths rv) s'
        | .div =>
          (evalStreamWith invokeFn env rhs v s).bind fun rv s' =>
            StreamOutcome.lift (applyBinUpdatePaths .div v paths rv) s'
        | .mod =>
          (evalStreamWith invokeFn env rhs v s).bind fun rv s' =>
            StreamOutcome.lift (applyBinUpdatePaths .mod v paths rv) s'
        | .definedOr =>
          (evalStreamWith invokeFn env rhs v s).bind fun rv s' =>
            StreamOutcome.lift (applyDefinedOrPaths v paths rv) s'
    | .pipe (.builtin "inputs" []) rhs, v, s =>
      match env.lookupFunc? "inputs" 0 with
      | some (.mk fnName [] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [] body capVars capFuncs
        (invokeFn "inputs" 0 { bindings := capVars, funcs := selfClosure :: capFuncs } body v s).bind
          fun u s' => evalStreamWith invokeFn env rhs u s'
      | _ =>
        pipeInputsLazy (fun u s' => evalStreamWith invokeFn env rhs u s') s
    | .pipe lhs rhs, v, s =>
      (evalStreamWith invokeFn env lhs v s).bind fun u s' =>
        evalStreamWith invokeFn env rhs u s'
    | .comma lhs rhs, v, s =>
      (evalStreamWith invokeFn env lhs v s).append fun s' =>
        evalStreamWith invokeFn env rhs v s'
    | .field target name opt, v, s =>
      (evalStreamWith invokeFn env target v s).bind fun t s' =>
        StreamOutcome.lift (indexField t name opt) s'
    | .index target idx opt, v, s =>
      (evalStreamWith invokeFn env target v s).bind fun t s1 =>
        (evalStreamWith invokeFn env idx v s1).bind fun i s2 =>
          StreamOutcome.lift (indexByValue t i opt) s2
    | .slice target start? stop? opt, v, s =>
      (evalStreamWith invokeFn env target v s).bind fun t s1 =>
        match start?, stop? with
        | none, none => StreamOutcome.lift (evalSliceVals t none none opt) s1
        | some se, none =>
          (evalStreamWith invokeFn env se v s1).bind fun sv s2 =>
            StreamOutcome.lift (evalSliceVals t (some sv) none opt) s2
        | none, some ee =>
          (evalStreamWith invokeFn env ee v s1).bind fun ev s2 =>
            StreamOutcome.lift (evalSliceVals t none (some ev) opt) s2
        | some se, some ee =>
          (evalStreamWith invokeFn env se v s1).bind fun sv s2 =>
            (evalStreamWith invokeFn env ee v s2).bind fun ev s3 =>
              StreamOutcome.lift (evalSliceVals t (some sv) (some ev) opt) s3
    | .iter target opt, v, s =>
      (evalStreamWith invokeFn env target v s).bind fun t s' =>
        StreamOutcome.lift (evalIterVal t opt) s'
    | .optional inner, v, s =>
      (evalStreamWith invokeFn env inner v s).suppressError
    | .tryCatch body handler?, v, s =>
      let res := evalStreamWith invokeFn env body v s
      match res.outcome.error? with
      | none => res
      | some err =>
        match handler? with
        | none => StreamOutcome.ok res.outcome.outputs res.rest
        | some h =>
          let errVal := JsonCarrier.mkString err.render
          (StreamOutcome.ok res.outcome.outputs res.rest).append fun s' =>
            evalStreamWith invokeFn env h errVal s'
    | .array none, _, s =>
      StreamOutcome.pure (JsonCarrier.mkArray []) s
    | .array (some elem), v, s =>
      let res := evalStreamWith invokeFn env elem v s
      match res.outcome.error? with
      | some e => StreamOutcome.fail e res.rest
      | none => StreamOutcome.pure (JsonCarrier.mkArray res.outcome.outputs) res.rest
    | .object entries, v, s =>
      evalObjEntriesStream invokeFn env entries v [[]] s
    | .cond pred thenB elseB, v, s =>
      (evalStreamWith invokeFn env pred v s).bind fun b s' =>
        if isFalsy b then evalStreamWith invokeFn env elseB v s'
        else evalStreamWith invokeFn env thenB v s'
    | .definedOr lhs rhs, v, s =>
      let res := evalStreamWith invokeFn env lhs v s
      let truthy := res.outcome.outputs.filter fun x => !isFalsy x
      match res.outcome.error? with
      | some e => { outcome := { outputs := truthy, error? := some e }, rest := res.rest }
      | none =>
        if truthy.isEmpty then evalStreamWith invokeFn env rhs v res.rest
        else StreamOutcome.ok truthy res.rest
    | .binOp .and lhs rhs, v, s =>
      (evalStreamWith invokeFn env lhs v s).bind fun a s1 =>
        if isFalsy a then StreamOutcome.pure (JsonCarrier.mkBool false) s1
        else (evalStreamWith invokeFn env rhs v s1).bind fun b s2 =>
          StreamOutcome.pure (JsonCarrier.mkBool (!isFalsy b)) s2
    | .binOp .or lhs rhs, v, s =>
      (evalStreamWith invokeFn env lhs v s).bind fun a s1 =>
        if !isFalsy a then StreamOutcome.pure (JsonCarrier.mkBool true) s1
        else (evalStreamWith invokeFn env rhs v s1).bind fun b s2 =>
          StreamOutcome.pure (JsonCarrier.mkBool (!isFalsy b)) s2
    | .binOp op lhs rhs, v, s =>
      (evalStreamWith invokeFn env lhs v s).bind fun a s1 =>
        (evalStreamWith invokeFn env rhs v s1).bind fun b s2 =>
          StreamOutcome.lift (evalBinOpVal op a b) s2
    | .neg inner, v, s =>
      (evalStreamWith invokeFn env inner v s).bind fun x s' =>
        match JsonCarrier.view x with
        | .number n => StreamOutcome.pure (JsonCarrier.mkNumber (Num.neg n)) s'
        | _ => StreamOutcome.fail (.typeError s!"{typeName x} cannot be negated") s'
    | .select pred, v, s =>
      (evalStreamWith invokeFn env pred v s).bind fun b s' =>
        if isFalsy b then StreamOutcome.empty s' else StreamOutcome.pure v s'
    | .builtin name [], v, s =>
      match env.lookupFunc? name 0 with
      | some (.mk fnName [] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [] body capVars capFuncs
        invokeFn name 0 { bindings := capVars, funcs := selfClosure :: capFuncs } body v s
      | _ =>
        if name == "input" then pullOne s
        else if name == "inputs" then pullAll s
        else if name == "recurse" then StreamOutcome.ok (recurseValues v) s
        else StreamOutcome.lift (evalNullaryBuiltin name v) s
    | .builtin name [arg], v, s =>
      match env.lookupFunc? name 1 with
      | some (.mk fnName [.val vname] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [.val vname] body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        (evalStreamWith invokeFn env arg v s).bind fun u s' =>
          invokeFn name 1 (calleeBase.bind vname u) body v s'
      | some (.mk fnName [.filter pname] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [.filter pname] body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        invokeFn name 1 (calleeBase.bindFilterParam pname arg env) body v s
      | some _ => StreamOutcome.fail (.typeError "function arity mismatch") s
      | none =>
        match name with
        | "has" =>
          (evalStreamWith invokeFn env arg v s).bind fun k s' =>
            match JsonCarrier.view v, JsonCarrier.view k with
            | .object kvs, .string str => StreamOutcome.pure (JsonCarrier.mkBool (hasAssoc kvs str)) s'
            | .array xs, .number n =>
              let idx := Num.truncInt n
              let ok := idx ≥ 0 && idx < Int.ofNat xs.length
              StreamOutcome.pure (JsonCarrier.mkBool ok) s'
            | _, _ =>
              StreamOutcome.fail (.typeError s!"Cannot check whether {typeName v} has a {typeName k} key") s'
        | "map" =>
          let elems := evalIterVal v false
          match elems.error? with
          | some e => StreamOutcome.fail e s
          | none =>
            let mapped := StreamOutcome.flatMapList (evalStreamWith invokeFn env arg) elems.outputs s
            match mapped.outcome.error? with
            | some e => StreamOutcome.fail e mapped.rest
            | none => StreamOutcome.pure (JsonCarrier.mkArray mapped.outcome.outputs) mapped.rest
        | "first" =>
          let res := evalStreamWith invokeFn env arg v s
          match res.outcome.outputs with
          | x :: _ => StreamOutcome.pure x res.rest
          | [] =>
            match res.outcome.error? with
            | some e => StreamOutcome.fail e res.rest
            | none => StreamOutcome.empty res.rest
        | "last" =>
          let res := evalStreamWith invokeFn env arg v s
          match res.outcome.error? with
          | some e => StreamOutcome.fail e res.rest
          | none =>
            match res.outcome.outputs.getLast? with
            | some x => StreamOutcome.pure x res.rest
            | none => StreamOutcome.empty res.rest
        | "error" =>
          (evalStreamWith invokeFn env arg v s).bind fun msgVal s' =>
            match JsonCarrier.view msgVal with
            | .string str => StreamOutcome.fail (.userError str) s'
            | _ => StreamOutcome.fail (.userError (typeName msgVal)) s'
        | "path" =>
          let res := evalPathsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env arg v
          match res.error? with
          | some e =>
            { outcome := { outputs := res.outputs.map (fun (p, _) => jqPathToJson p), error? := some e },
              rest := s }
          | none => StreamOutcome.ok (res.outputs.map (fun (p, _) => jqPathToJson p)) s
        | "del" =>
          let res := evalPathsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env arg v
          match res.error? with
          | some e => StreamOutcome.fail e s
          | none => StreamOutcome.lift (delPaths v (res.outputs.map Prod.fst)) s
        | "getpath" =>
          (evalStreamWith invokeFn env arg v s).bind fun pVal s' =>
            match jqPathOfJson? pVal with
            | some p => StreamOutcome.lift (getPath v p) s'
            | none => StreamOutcome.fail (.typeError "Path must be specified as an array") s'
        | "delpaths" =>
          (evalStreamWith invokeFn env arg v s).bind fun psVal s' =>
            match JsonCarrier.view psVal with
            | .array items =>
              match items.mapM jqPathOfJson? with
              | some ps => StreamOutcome.lift (delPaths v ps) s'
              | none => StreamOutcome.fail (.typeError "Paths must be specified as an array of arrays") s'
            | _ => StreamOutcome.fail (.typeError "Paths must be specified as an array") s'
        | "recurse" =>
          StreamOutcome.lift
            (runRecurse1 (evalWithCall (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env arg)
              defaultCallFuel v) s
        | _ => StreamOutcome.fail (.unknownBuiltin name 1) s
    | .builtin "setpath" [pExpr, vExpr], v, s =>
      match env.lookupFunc? "setpath" 2 with
      | some (.mk fnName params body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName params body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        bindEnvStream (bindFuncArgsStream invokeFn env params [pExpr, vExpr] calleeBase v s)
          fun calleeEnv s' => invokeFn "setpath" 2 calleeEnv body v s'
      | none =>
        (evalStreamWith invokeFn env pExpr v s).bind fun pVal s1 =>
          match jqPathOfJson? pVal with
          | none => StreamOutcome.fail (.typeError "Path must be specified as an array") s1
          | some p =>
            (evalStreamWith invokeFn env vExpr v s1).bind fun newVal s2 =>
              StreamOutcome.lift (setPath v p newVal) s2
    | .builtin "recurse" [fExpr, condExpr], v, s =>
      match env.lookupFunc? "recurse" 2 with
      | some (.mk fnName params body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName params body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        bindEnvStream (bindFuncArgsStream invokeFn env params [fExpr, condExpr] calleeBase v s)
          fun calleeEnv s' => invokeFn "recurse" 2 calleeEnv body v s'
      | none =>
        StreamOutcome.lift
          (runRecurse2
            (evalWithCall (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env fExpr)
            (evalWithCall (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env condExpr)
            defaultCallFuel v) s
    | .builtin name args, v, s =>
      match env.lookupFunc? name args.length with
      | some (.mk fnName params body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName params body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        bindEnvStream (bindFuncArgsStream invokeFn env params args calleeBase v s)
          fun calleeEnv s' => invokeFn name args.length calleeEnv body v s'
      | none => StreamOutcome.fail (.unknownBuiltin name args.length) s

  def bindFuncArgsStream {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → InputStream V → StreamOutcome V)
      (callerEnv : Env V) :
      List Param → List Expr → Env V → V → InputStream V → Outcome (Env V) × InputStream V
    | [], [], calleeEnv, _, s => (Outcome.pure calleeEnv, s)
    | .filter pname :: ps, argExpr :: rest, calleeEnv, v, s =>
      bindFuncArgsStream invokeFn callerEnv ps rest
        (calleeEnv.bindFilterParam pname argExpr callerEnv) v s
    | .val vname :: ps, argExpr :: rest, calleeEnv, v, s =>
      let argRes := evalStreamWith invokeFn callerEnv argExpr v s
      let (outEnvs, sFinal) :=
        flatMapEnvStream
          (fun u s' => bindFuncArgsStream invokeFn callerEnv ps rest (calleeEnv.bind vname u) v s')
          argRes.outcome.outputs argRes.rest
      match outEnvs.error? with
      | some _ => (outEnvs, sFinal)
      | none => ({ outputs := outEnvs.outputs, error? := argRes.outcome.error? }, sFinal)
    | _, _, _, _, s => (Outcome.fail (.typeError "function arity mismatch"), s)

  def evalObjEntriesStream {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → InputStream V → StreamOutcome V)
      (env : Env V) :
      List (ObjEntry Expr) → V → List (List (String × V)) → InputStream V → StreamOutcome V
    | [], _, partials, s =>
      StreamOutcome.ok (partials.map fun kvs => JsonCarrier.mkObject kvs) s
    | ⟨k, valExpr⟩ :: rest, v, partials, s =>
      let (keyRes, s1) : Outcome String × InputStream V :=
        match k with
        | .lit name => (Outcome.pure name, s)
        | .expr kExpr =>
          let kr := evalStreamWith invokeFn env kExpr v s
          let mapped := Outcome.flatMapList (fun kv =>
            match JsonCarrier.view kv with
            | .string str => Outcome.pure str
            | _ => Outcome.fail (.typeError s!"Cannot use {typeName kv} as object key"))
            kr.outcome.outputs
          match mapped.error? with
          | some e => ({ outputs := mapped.outputs, error? := some e }, kr.rest)
          | none => ({ outputs := mapped.outputs, error? := kr.outcome.error? }, kr.rest)
      match keyRes.error? with
      | some e => StreamOutcome.fail e s1
      | none =>
        let valRes := evalStreamWith invokeFn env valExpr v s1
        match valRes.outcome.error? with
        | some e => StreamOutcome.fail e valRes.rest
        | none =>
          let nextPartials :=
            partials.flatMap fun p =>
              keyRes.outputs.flatMap fun kn =>
                valRes.outcome.outputs.map fun vv =>
                  setAssoc p kn vv
          evalObjEntriesStream invokeFn env rest v nextPartials valRes.rest
end

/-- Evaluate a `jq` `Expr` with explicit bounded call-depth `fuel` and shared `InputStream V`. -/
def evalStreamFuel {V : Type} [JsonCarrier V] :
    Nat → Env V → Expr → V → InputStream V → StreamOutcome V
  | 0, env, e, v, s =>
    evalStreamWith (fun name arity _ _ _ s' => StreamOutcome.fail (.callDepthExceeded name arity) s')
      env e v s
  | fuel + 1, env, e, v, s =>
    evalStreamWith (fun _ _ calleeEnv body val s' => evalStreamFuel fuel calleeEnv body val s')
      env e v s

/-- Evaluate a `jq` `Expr` on `(v, s)` under `env` using `defaultCallFuel` (64). -/
def evalStream {V : Type} [JsonCarrier V] (env : Env V) (e : Expr) (v : V) (s : InputStream V) :
    StreamOutcome V :=
  evalStreamFuel defaultCallFuel env e v s

/-- Execute a compiled filter on one input value `v` with remaining stream `s` (CLI seam). -/
def runCompiledStream {V : Type} [JsonCarrier V] (c : Compiled) (v : V) (s : InputStream V)
    (env : Env V := Env.empty) : StreamOutcome V :=
  evalStream env c.expr v s

/-- Parse and execute a filter on `(v, s)` (e.g., `-n` mode passes `v := mkNull`). -/
def runStream {V : Type} [JsonCarrier V] (src : String) (v : V) (s : InputStream V)
    (env : Env V := Env.empty) : Except ParseError (StreamOutcome V) := do
  let c ← compile src
  .ok (runCompiledStream c v s env)

/-- Top-level multi-input loop (non-`-n` mode): repeatedly pulls one top-level `.value v`
from `s`, runs `c` on `(v, rest)` threading the shared cursor, and concatenates outputs
until EOF or error. Bounded by `s.length` steps. -/
def runStreamLoop {V : Type} [JsonCarrier V] (c : Compiled) (s : InputStream V)
    (env : Env V := Env.empty) : StreamOutcome V :=
  go s.length s
where
  go : Nat → InputStream V → StreamOutcome V
    | 0, rem => StreamOutcome.empty rem
    | _ + 1, [] => StreamOutcome.empty []
    | _ + 1, .parseError msg :: rem => StreamOutcome.fail (.inputParseError msg) rem
    | fuel + 1, .value v :: rem =>
      let r := runCompiledStream c v rem env
      r.append (go fuel)

/-! ## Conservative static check for `input`/`inputs` pulls (`mayPullStream`) -/

mutual
  /-- Conservatively returns `true` iff `e` syntactically contains any `input` or `inputs`
  0-arity call anywhere in its AST (including inside `def` bodies, untaken branches, and
  filter arguments). When `false`, evaluating `e` never touches the `InputStream` cursor. -/
  def mayPullStream : Expr → Bool
    | .identity | .lit _ | .empty | .var _ | .breakLabel _ => false
    | .builtin name [] => name == "input" || name == "inputs"
    | .builtin _ args => mayPullStreamList args
    | .pipe a b | .comma a b | .definedOr a b | .binOp _ a b | .update _ a b =>
      mayPullStream a || mayPullStream b
    | .field t _ _ | .iter t _ | .optional t | .neg t | .select t | .label _ t =>
      mayPullStream t
    | .index t i _ => mayPullStream t || mayPullStream i
    | .slice t s? e? _ =>
      mayPullStream t || mayPullStreamOpt s? || mayPullStreamOpt e?
    | .tryCatch b h? => mayPullStream b || mayPullStreamOpt h?
    | .array e? => mayPullStreamOpt e?
    | .object es => mayPullStreamObjEntries es
    | .cond p t e => mayPullStream p || mayPullStream t || mayPullStream e
    | .bind v ps b => mayPullStream v || mayPullStreamPats ps || mayPullStream b
    | .reduce s ps i u =>
      mayPullStream s || mayPullStreamPats ps || mayPullStream i || mayPullStream u
    | .foreach s ps i u e? =>
      mayPullStream s || mayPullStreamPats ps || mayPullStream i ||
      mayPullStream u || mayPullStreamOpt e?
    | .defFunc _ _ b r => mayPullStream b || mayPullStream r

  def mayPullStreamOpt : Option Expr → Bool
    | none => false
    | some e => mayPullStream e

  def mayPullStreamList : List Expr → Bool
    | [] => false
    | e :: es => mayPullStream e || mayPullStreamList es

  def mayPullStreamObjEntries : List (ObjEntry Expr) → Bool
    | [] => false
    | ⟨.lit _, v⟩ :: rest => mayPullStream v || mayPullStreamObjEntries rest
    | ⟨.expr k, v⟩ :: rest =>
      mayPullStream k || mayPullStream v || mayPullStreamObjEntries rest

  def mayPullStreamPat : Pattern Expr → Bool
    | .var _ => false
    | .array ps => mayPullStreamPats ps
    | .object es => mayPullStreamPatObjEntries es

  def mayPullStreamPats : List (Pattern Expr) → Bool
    | [] => false
    | p :: ps => mayPullStreamPat p || mayPullStreamPats ps

  def mayPullStreamPatObjEntries : List (PatObjEntry Expr (Pattern Expr)) → Bool
    | [] => false
    | .field (.lit _) p :: rest => mayPullStreamPat p || mayPullStreamPatObjEntries rest
    | .field (.expr k) p :: rest =>
      mayPullStream k || mayPullStreamPat p || mayPullStreamPatObjEntries rest
    | .bindVar _ none :: rest => mayPullStreamPatObjEntries rest
    | .bindVar _ (some p) :: rest => mayPullStreamPat p || mayPullStreamPatObjEntries rest
end

/-! ## Core cursor-threading theorems -/

section StreamLaws

variable {V : Type} [JsonCarrier V]

theorem evalStream_identity (env : Env V) (v : V) (s : InputStream V) :
    evalStream env .identity v s = StreamOutcome.pure v s := rfl

theorem evalStream_empty (env : Env V) (v : V) (s : InputStream V) :
    evalStream env .empty v s = StreamOutcome.empty s := rfl

theorem evalStream_input_value (bs : List (String × V)) (v x : V) (rest : InputStream V) :
    evalStream { bindings := bs, funcs := [] } (.builtin "input" []) v (.value x :: rest) =
      StreamOutcome.pure x rest := rfl

theorem evalStream_input_eof (bs : List (String × V)) (v : V) :
    evalStream { bindings := bs, funcs := [] } (.builtin "input" []) v [] =
      StreamOutcome.fail .inputEof [] := rfl

theorem evalStream_input_parseError (bs : List (String × V)) (v : V) (msg : String)
    (rest : InputStream V) :
    evalStream { bindings := bs, funcs := [] } (.builtin "input" []) v (.parseError msg :: rest) =
      StreamOutcome.fail (.inputParseError msg) rest := rfl

/-- Formally proves shared cursor threading (NOT a local copy per branch):
`input, input` on `[.value x, .value y, .value z]` yields `([x, y], [.value z])`. -/
theorem evalStream_comma_threads_cursor (bs : List (String × V)) (v x y z : V) :
    evalStream { bindings := bs, funcs := [] }
      (.comma (.builtin "input" []) (.builtin "input" [])) v
      [.value x, .value y, .value z] =
      StreamOutcome.ok [x, y] [.value z] := rfl

end StreamLaws

end Silmaril.Formats.Jq.Stream
