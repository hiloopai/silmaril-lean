module

public import Silmaril.Formats.Jq.Thms
public import Silmaril.Formats.Jq.Simp
public import Silmaril.Formats.Jq.Syntax

/-!
# Kernel-checked `jq_eval` tactic, cache theorems, and opt-in extension hooks

Provides:
1. **Single-step kernel unfolding rules (`@[jq_eval]`)** for `eval`, `evalObjEntries`,
   `Outcome`, `Env`, `Num`, `JsonCarrier`, and `LawfulJsonCarrier`.
2. **Cache theorems** (`run_of_parse`, `ParsedQuery.run_eq`, `eval_pipe_cached`,
   `eval_pipe_cached_pure`, `eval_comma_cached_left`, `eval_array_cached`,
   `eval_select_cached_true`, `eval_select_cached_false`) allowing parsed queries and
   intermediate sub-filter evaluations to be proved once and reused without re-parsing
   or re-evaluating in downstream proofs.
3. **Kernel-checked `jq_eval` tactic** (`jq_eval` and `jq_eval [h1, h2, ...]`):
   reduces `jq` queries in the Lean kernel using the extensible `@[jq_eval]` simp set
   (standard axioms only; no unverified native reduction). Downstream modules may opt in
   by tagging carrier view equations or cached evaluation theorems with `@[jq_eval]`.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Formats.Jq

/-! ## Parse-cache and evaluation-cache theorems -/

/-- If `parse src = .ok e` is cached, `run src v env` reduces directly to `.ok (eval env e v)`
without re-running the parser. -/
theorem run_of_parse {V : Type} [JsonCarrier V] {src : String} {e : Expr}
    (hp : parse src = .ok e) (v : V) (env : Env V := Env.empty) :
    run src v env = .ok (eval env e v) := by
  simp [run, compile, runCompiled, hp, Bind.bind, Except.bind]

/-- A kernel-certified `ParsedQuery` (e.g. from `jq_cert"..."`) immediately supplies its
cached parse theorem to `run`. -/
theorem ParsedQuery.run_eq {V : Type} [JsonCarrier V] (q : ParsedQuery) (v : V)
    (env : Env V := Env.empty) :
    run q.compiled.source v env = .ok (eval env q.compiled.expr v) :=
  run_of_parse q.parse_eq v env

@[jq_eval] theorem runCompiled_eq_eval {V : Type} [JsonCarrier V] (c : Compiled) (v : V)
    (env : Env V) :
    runCompiled c v env = eval env c.expr v := rfl

/-- Reuse a cached evaluation `eval env p v = Outcome.ok xs` inside a pipe `p | q`. -/
theorem eval_pipe_cached {V : Type} [JsonCarrier V] {env : Env V} {p q : Expr} {v : V}
    {xs : List V} (h : eval env p v = Outcome.ok xs) :
    eval env (.pipe p q) v = Outcome.flatMapList (eval env q) xs := by
  change (eval env p v).bind (eval env q) = _
  rw [h]
  simp only [Outcome.bind, Outcome.ok]
  cases Outcome.flatMapList (eval env q) xs with
  | mk outs err =>
    cases err <;> rfl

/-- Reuse a cached single-value evaluation `eval env p v = Outcome.pure u` inside `p | q`. -/
theorem eval_pipe_cached_pure {V : Type} [JsonCarrier V] {env : Env V} {p q : Expr} {v u : V}
    (h : eval env p v = Outcome.pure u) :
    eval env (.pipe p q) v = eval env q u := by
  change (eval env p v).bind (eval env q) = _
  rw [h]
  exact Outcome.bind_pure_left u (eval env q)

/-- Reuse a cached left-hand evaluation `eval env p v = Outcome.ok xs` inside `p, q`. -/
theorem eval_comma_cached_left {V : Type} [JsonCarrier V] {env : Env V} {p q : Expr} {v : V}
    {xs : List V} (h : eval env p v = Outcome.ok xs) :
    eval env (.comma p q) v =
      { outputs := xs ++ (eval env q v).outputs, error? := (eval env q v).error? } := by
  change (eval env p v).append (eval env q v) = _
  rw [h]
  rfl

/-- Reuse a cached evaluation `eval env e v = Outcome.ok xs` inside `[e]`. -/
theorem eval_array_cached {V : Type} [JsonCarrier V] {env : Env V} {e : Expr} {v : V}
    {xs : List V} (h : eval env e v = Outcome.ok xs) :
    eval env (.array (some e)) v = Outcome.pure (JsonCarrier.mkArray xs) :=
  eval_array_ok env e v xs h

/-- Reuse a cached truthy predicate evaluation in `select(pred)`. -/
theorem eval_select_cached_true {V : Type} [JsonCarrier V] {env : Env V} {pred : Expr} {v b : V}
    (h : eval env pred v = Outcome.pure b) (ht : isFalsy b = false) :
    eval env (.select pred) v = Outcome.pure v := by
  rw [eval_select_eq, h, Outcome.bind_pure_left, ht]
  rfl

/-- Reuse a cached falsy predicate evaluation in `select(pred)`. -/
theorem eval_select_cached_false {V : Type} [JsonCarrier V] {env : Env V} {pred : Expr} {v b : V}
    (h : eval env pred v = Outcome.pure b) (hf : isFalsy b = true) :
    eval env (.select pred) v = Outcome.empty := by
  rw [eval_select_eq, h, Outcome.bind_pure_left, hf]
  rfl

/-! ## `@[jq_eval]` single-step unfolding rules for `eval` and `evalObjEntries` -/

section EvalSteps

variable {V : Type} [JsonCarrier V]

@[jq_eval] theorem eval_identity_step (env : Env V) (v : V) :
    eval env .identity v = Outcome.pure v := rfl

@[jq_eval] theorem eval_lit_step (env : Env V) (l : Literal) (v : V) :
    eval env (.lit l) v = Outcome.pure (evalLiteral l) := rfl

@[jq_eval] theorem eval_empty_step (env : Env V) (v : V) :
    eval env .empty v = Outcome.empty := rfl

@[jq_eval] theorem eval_var_step (env : Env V) (name : String) (v : V) :
    eval env (.var name) v =
      match env.lookup? name with
      | some val => Outcome.pure val
      | none => Outcome.fail (.unboundVar name) := rfl

@[jq_eval] theorem eval_bind_var_step (env : Env V) (valExpr : Expr) (name : String)
    (body : Expr) (v : V) :
    eval env (.bind valExpr [.var name] body) v =
      (eval env valExpr v).bind (fun u => eval (env.bind name u) body v) := rfl

@[jq_eval] theorem eval_reduce_var_step (env : Env V) (source : Expr) (name : String)
    (init update : Expr) (v : V) :
    eval env (.reduce source [.var name] init update) v =
      (eval env init v).bind (fun acc0 =>
        let srcRes := eval env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          runReduceLoop (fun u => Outcome.pure (env.bind name u))
            (fun env' acc => eval env' update acc) srcRes.outputs acc0) := rfl

@[jq_eval] theorem eval_foreach_var_none_step (env : Env V) (source : Expr) (name : String)
    (init update : Expr) (v : V) :
    eval env (.foreach source [.var name] init update none) v =
      (eval env init v).bind (fun acc0 =>
        let srcRes := eval env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          runForeachLoop (fun u => Outcome.pure (env.bind name u))
            (fun env' acc => eval env' update acc)
            (fun _ acc' => Outcome.pure acc') srcRes.outputs acc0) := rfl

@[jq_eval] theorem eval_foreach_var_some_step (env : Env V) (source : Expr) (name : String)
    (init update extract : Expr) (v : V) :
    eval env (.foreach source [.var name] init update (some extract)) v =
      (eval env init v).bind (fun acc0 =>
        let srcRes := eval env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          runForeachLoop (fun u => Outcome.pure (env.bind name u))
            (fun env' acc => eval env' update acc)
            (fun env' acc' => eval env' extract acc') srcRes.outputs acc0) := rfl

@[jq_eval] theorem eval_pipe_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.pipe lhs rhs) v = (eval env lhs v).bind (eval env rhs) := rfl

@[jq_eval] theorem eval_comma_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.comma lhs rhs) v = (eval env lhs v).append (eval env rhs v) := rfl

@[jq_eval] theorem eval_field_step (env : Env V) (target : Expr) (name : String)
    (opt : Bool) (v : V) :
    eval env (.field target name opt) v =
      (eval env target v).bind (fun t => indexField t name opt) := rfl

@[jq_eval] theorem eval_index_step (env : Env V) (target idx : Expr) (opt : Bool) (v : V) :
    eval env (.index target idx opt) v =
      (eval env target v).bind (fun t => (eval env idx v).bind (fun i => indexByValue t i opt)) :=
  rfl

@[jq_eval] theorem eval_slice_none_none_step (env : Env V) (target : Expr) (opt : Bool) (v : V) :
    eval env (.slice target none none opt) v =
      (eval env target v).bind (fun t => evalSliceVals t none none opt) := rfl

@[jq_eval] theorem eval_slice_some_none_step (env : Env V) (target s : Expr) (opt : Bool) (v : V) :
    eval env (.slice target (some s) none opt) v =
      (eval env target v).bind (fun t =>
        (eval env s v).bind (fun sv => evalSliceVals t (some sv) none opt)) := rfl

@[jq_eval] theorem eval_slice_none_some_step (env : Env V) (target e : Expr) (opt : Bool) (v : V) :
    eval env (.slice target none (some e) opt) v =
      (eval env target v).bind (fun t =>
        (eval env e v).bind (fun ev => evalSliceVals t none (some ev) opt)) := rfl

@[jq_eval] theorem eval_slice_some_some_step (env : Env V) (target s e : Expr)
    (opt : Bool) (v : V) :
    eval env (.slice target (some s) (some e) opt) v =
      (eval env target v).bind (fun t =>
        (eval env s v).bind (fun sv =>
          (eval env e v).bind (fun ev => evalSliceVals t (some sv) (some ev) opt))) := rfl

@[jq_eval] theorem eval_iter_step (env : Env V) (target : Expr) (opt : Bool) (v : V) :
    eval env (.iter target opt) v = (eval env target v).bind (fun t => evalIterVal t opt) := rfl

@[jq_eval] theorem eval_optional_step (env : Env V) (inner : Expr) (v : V) :
    eval env (.optional inner) v = (eval env inner v).suppressError := rfl

@[jq_eval] theorem eval_array_none_step (env : Env V) (v : V) :
    eval env (.array none) v = Outcome.pure (JsonCarrier.mkArray []) := rfl

@[jq_eval] theorem eval_array_some_step (env : Env V) (elem : Expr) (v : V) :
    eval env (.array (some elem)) v =
      let res := eval env elem v
      match res.error? with
      | some e => Outcome.fail e
      | none => Outcome.pure (JsonCarrier.mkArray res.outputs) := rfl

@[jq_eval] theorem eval_object_step (env : Env V) (entries : List (ObjEntry Expr)) (v : V) :
    eval env (.object entries) v = evalObjEntries env entries v [[]] := rfl

@[jq_eval] theorem eval_cond_step (env : Env V) (pred thenB elseB : Expr) (v : V) :
    eval env (.cond pred thenB elseB) v =
      (eval env pred v).bind (fun b => if isFalsy b then eval env elseB v else eval env thenB v) :=
  rfl

@[jq_eval] theorem eval_definedOr_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.definedOr lhs rhs) v =
      let res := eval env lhs v
      let truthy := res.outputs.filter (fun x => !isFalsy x)
      match res.error? with
      | some e => { outputs := truthy, error? := some e }
      | none => if truthy.isEmpty then eval env rhs v else Outcome.ok truthy := rfl

@[jq_eval] theorem eval_binOp_and_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .and lhs rhs) v =
      (eval env lhs v).bind (fun a =>
        if isFalsy a then Outcome.pure (JsonCarrier.mkBool false)
        else (eval env rhs v).bind (fun b => Outcome.pure (JsonCarrier.mkBool (!isFalsy b)))) := rfl

@[jq_eval] theorem eval_binOp_or_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .or lhs rhs) v =
      (eval env lhs v).bind (fun a =>
        if !isFalsy a then Outcome.pure (JsonCarrier.mkBool true)
        else (eval env rhs v).bind (fun b => Outcome.pure (JsonCarrier.mkBool (!isFalsy b)))) := rfl

@[jq_eval] theorem eval_binOp_eq_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .eq lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .eq a b)) := rfl

@[jq_eval] theorem eval_binOp_neq_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .neq lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .neq a b)) := rfl

@[jq_eval] theorem eval_binOp_lt_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .lt lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .lt a b)) := rfl

@[jq_eval] theorem eval_binOp_le_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .le lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .le a b)) := rfl

@[jq_eval] theorem eval_binOp_gt_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .gt lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .gt a b)) := rfl

@[jq_eval] theorem eval_binOp_ge_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .ge lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .ge a b)) := rfl

@[jq_eval] theorem eval_binOp_add_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .add lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .add a b)) := rfl

@[jq_eval] theorem eval_binOp_sub_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .sub lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .sub a b)) := rfl

@[jq_eval] theorem eval_binOp_mul_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .mul lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .mul a b)) := rfl

@[jq_eval] theorem eval_binOp_div_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .div lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .div a b)) := rfl

@[jq_eval] theorem eval_binOp_mod_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.binOp .mod lhs rhs) v =
      (eval env lhs v).bind (fun a => (eval env rhs v).bind (fun b => evalBinOpVal .mod a b)) := rfl

@[jq_eval] theorem eval_neg_step (env : Env V) (inner : Expr) (v : V) :
    eval env (.neg inner) v =
      (eval env inner v).bind (fun x =>
        match JsonCarrier.view x with
        | .number n => Outcome.pure (JsonCarrier.mkNumber (Num.neg n))
        | _ => Outcome.fail (.typeError s!"{typeName x} cannot be negated")) := rfl

@[jq_eval] theorem eval_select_step (env : Env V) (pred : Expr) (v : V) :
    eval env (.select pred) v =
      (eval env pred v).bind (fun b => if isFalsy b then Outcome.empty else Outcome.pure v) := rfl

@[jq_eval] theorem eval_defFunc_step (env : Env V) (name : String) (params : List Param)
    (body rest : Expr) (v : V) :
    eval env (.defFunc name params body rest) v =
      eval (env.bindFunc name params body) rest v := rfl

@[jq_eval] theorem eval_breakLabel_step (env : Env V) (name : String) (v : V) :
    eval env (.breakLabel name) v = Outcome.fail (.breakLabel name) := rfl

@[jq_eval] theorem eval_label_step (env : Env V) (name : String) (body : Expr) (v : V) :
    eval env (.label name body) v =
      let res := eval env body v
      match res.error? with
      | some (.breakLabel bname) =>
        if bname == name then Outcome.ok res.outputs else res
      | _ => res := rfl

theorem eval_builtin_0_eq (env : Env V) (name : String) (v : V) :
    eval env (.builtin name []) v =
      match env.lookupFunc? name 0 with
      | some (.mk fnName [] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [] body capVars capFuncs
        evalFuel (defaultCallFuel - 1)
          { bindings := capVars, funcs := selfClosure :: capFuncs } body v
      | _ =>
        if name == "recurse" then Outcome.ok (recurseValues v)
        else evalNullaryBuiltin name v := rfl

@[jq_eval] theorem eval_builtin_0_step (env : Env V) (name : String) (v : V)
    (h : env.funcs = []) :
    eval env (.builtin name []) v =
      if name == "recurse" then Outcome.ok (recurseValues v)
      else evalNullaryBuiltin name v := by
  cases env with
  | mk bs fs =>
    simp only at h
    subst h
    rfl

@[jq_eval] theorem eval_userFunc_0_step (env : Env V) (name fnName : String) (body : Expr)
    (capVars : List (String × V)) (capFuncs : List (FuncClosure V)) (v : V)
    (h : env.lookupFunc? name 0 = some (.mk fnName [] body capVars capFuncs)) :
    eval env (.builtin name []) v =
      evalFuel (defaultCallFuel - 1)
        { bindings := capVars, funcs := .mk fnName [] body capVars capFuncs :: capFuncs } body v := by
  rw [eval_builtin_0_eq, h]

@[jq_eval] theorem eval_builtin_map_step (env : Env V) (arg : Expr) (v : V)
    (h : env.funcs = []) :
    eval env (.builtin "map" [arg]) v =
      let elems := evalIterVal v false
      match elems.error? with
      | some e => Outcome.fail e
      | none =>
        let mapped := Outcome.flatMapList (eval env arg) elems.outputs
        match mapped.error? with
        | some e => Outcome.fail e
        | none => Outcome.pure (JsonCarrier.mkArray mapped.outputs) := by
  cases env with
  | mk bs fs =>
    simp only at h
    subst h
    rfl

@[jq_eval] theorem eval_builtin_has_step (env : Env V) (arg : Expr) (v : V)
    (h : env.funcs = []) :
    eval env (.builtin "has" [arg]) v =
      (eval env arg v).bind (fun k =>
        match JsonCarrier.view v, JsonCarrier.view k with
        | .object kvs, .string s => Outcome.pure (JsonCarrier.mkBool (hasAssoc kvs s))
        | .array xs, .number n =>
          let idx := Num.truncInt n
          let ok := idx ≥ 0 && idx < Int.ofNat xs.length
          Outcome.pure (JsonCarrier.mkBool ok)
        | _, _ =>
          Outcome.fail (.typeError s!"Cannot check whether {typeName v} has a {typeName k} key")) := by
  cases env with
  | mk bs fs =>
    simp only at h
    subst h
    rfl

@[jq_eval] theorem eval_builtin_error1_step (env : Env V) (arg : Expr) (v : V)
    (h : env.funcs = []) :
    eval env (.builtin "error" [arg]) v =
      (eval env arg v).bind (fun msgVal =>
        match JsonCarrier.view msgVal with
        | .string s => Outcome.fail (.userError s)
        | _ => Outcome.fail (.userError (typeName msgVal))) := by
  cases env with
  | mk bs fs =>
    simp only at h
    subst h
    rfl

theorem eval_builtin_1_eq (env : Env V) (name : String) (arg : Expr) (v : V) :
    eval env (.builtin name [arg]) v =
      match env.lookupFunc? name 1 with
      | some (.mk fnName [.val vname] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [.val vname] body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        (eval env arg v).bind fun u =>
          evalFuel (defaultCallFuel - 1) (calleeBase.bind vname u) body v
      | some (.mk fnName [.filter pname] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [.filter pname] body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        evalFuel (defaultCallFuel - 1) (calleeBase.bindFilterParam pname arg env) body v
      | some _ => Outcome.fail (.typeError "function arity mismatch")
      | none =>
        match name with
        | "has" =>
          (eval env arg v).bind fun k =>
            match JsonCarrier.view v, JsonCarrier.view k with
            | .object kvs, .string s => Outcome.pure (JsonCarrier.mkBool (hasAssoc kvs s))
            | .array xs, .number n =>
              let idx := Num.truncInt n
              let ok := idx ≥ 0 && idx < Int.ofNat xs.length
              Outcome.pure (JsonCarrier.mkBool ok)
            | _, _ =>
              Outcome.fail (.typeError s!"Cannot check whether {typeName v} has a {typeName k} key")
        | "map" =>
          let elems := evalIterVal v false
          match elems.error? with
          | some e => Outcome.fail e
          | none =>
            let mapped := Outcome.flatMapList (eval env arg) elems.outputs
            match mapped.error? with
            | some e => Outcome.fail e
            | none => Outcome.pure (JsonCarrier.mkArray mapped.outputs)
        | "first" =>
          let res := eval env arg v
          match res.outputs with
          | x :: _ => Outcome.pure x
          | [] =>
            match res.error? with
            | some e => Outcome.fail e
            | none => Outcome.empty
        | "last" =>
          let res := eval env arg v
          match res.error? with
          | some e => Outcome.fail e
          | none =>
            match res.outputs.getLast? with
            | some x => Outcome.pure x
            | none => Outcome.empty
        | "error" =>
          (eval env arg v).bind fun msgVal =>
            match JsonCarrier.view msgVal with
            | .string s => Outcome.fail (.userError s)
            | _ => Outcome.fail (.userError (typeName msgVal))
        | "path" =>
          let res := evalPathsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env arg v
          match res.error? with
          | some e => { outputs := res.outputs.map (fun (p, _) => jqPathToJson p), error? := some e }
          | none => Outcome.ok (res.outputs.map (fun (p, _) => jqPathToJson p))
        | "del" =>
          let res := evalPathsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env arg v
          match res.error? with
          | some e => Outcome.fail e
          | none => delPaths v (res.outputs.map Prod.fst)
        | "getpath" =>
          (eval env arg v).bind fun pVal =>
            match jqPathOfJson? pVal with
            | some p => getPath v p
            | none => Outcome.fail (.typeError "Path must be specified as an array")
        | "delpaths" =>
          (eval env arg v).bind fun psVal =>
            match JsonCarrier.view psVal with
            | .array items =>
              match items.mapM jqPathOfJson? with
              | some ps => delPaths v ps
              | none => Outcome.fail (.typeError "Paths must be specified as an array of arrays")
            | _ => Outcome.fail (.typeError "Paths must be specified as an array")
        | "recurse" =>
          runRecurse1 (eval env arg) defaultCallFuel v
        | _ => Outcome.fail (.unknownBuiltin name 1) := rfl

@[jq_eval] theorem eval_userFunc_val1_step (env : Env V) (name fnName vname : String)
    (body argExpr : Expr) (capVars : List (String × V)) (capFuncs : List (FuncClosure V)) (v : V)
    (h : env.lookupFunc? name 1 = some (.mk fnName [.val vname] body capVars capFuncs)) :
    eval env (.builtin name [argExpr]) v =
      (eval env argExpr v).bind (fun u =>
        evalFuel (defaultCallFuel - 1)
          ((Env.mk capVars (.mk fnName [.val vname] body capVars capFuncs :: capFuncs)).bind vname u)
          body v) := by
  rw [eval_builtin_1_eq, h]

@[jq_eval] theorem eval_userFunc_filter1_step (env : Env V) (name fnName pname : String)
    (body argExpr : Expr) (capVars : List (String × V)) (capFuncs : List (FuncClosure V)) (v : V)
    (h : env.lookupFunc? name 1 = some (.mk fnName [.filter pname] body capVars capFuncs)) :
    eval env (.builtin name [argExpr]) v =
      evalFuel (defaultCallFuel - 1)
        ((Env.mk capVars (.mk fnName [.filter pname] body capVars capFuncs :: capFuncs)).bindFilterParam
          pname argExpr env)
        body v := by
  rw [eval_builtin_1_eq, h]

@[jq_eval] theorem eval_update_pipe_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.update .pipe lhs rhs) v =
      let pathRes :=
        evalPathsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env lhs v
      match pathRes.error? with
      | some e => Outcome.fail e
      | none =>
        applyPipeUpdates (fun cur => eval env rhs cur) v (pathRes.outputs.map Prod.fst) [] := rfl

@[jq_eval] theorem eval_update_set_step (env : Env V) (lhs rhs : Expr) (v : V) :
    eval env (.update .set lhs rhs) v =
      let pathRes :=
        evalPathsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env lhs v
      match pathRes.error? with
      | some e => Outcome.fail e
      | none =>
        (eval env rhs v).bind fun newVal =>
          applySetPaths v (pathRes.outputs.map Prod.fst) newVal := rfl

@[jq_eval] theorem evalPathsWith_identity_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V) (env : Env V) (v : V) :
    evalPathsWith invokeFn env .identity v = Outcome.pure ([], v) := rfl

@[jq_eval] theorem evalPathsWith_field_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
    (env : Env V) (target : Expr) (name : String) (opt : Bool) (v : V) :
    evalPathsWith invokeFn env (.field target name opt) v =
      (evalPathsWith invokeFn env target v).bind (fun (p, t) =>
        (indexField t name opt).bind (fun child => Outcome.pure (p ++ [.field name], child))) := rfl

@[jq_eval] theorem evalPathsWith_slice_some_some_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
    (env : Env V) (target s e : Expr) (opt : Bool) (v : V) :
    evalPathsWith invokeFn env (.slice target (some s) (some e) opt) v =
      (evalPathsWith invokeFn env target v).bind (fun (p, t) =>
        (evalWithCall invokeFn env s v).bind (fun sv =>
          (evalWithCall invokeFn env e v).bind (fun ev =>
            let sNum? := match JsonCarrier.view sv with
              | .null => some none
              | .number n => some (some n)
              | _ => none
            let eNum? := match JsonCarrier.view ev with
              | .null => some none
              | .number n => some (some n)
              | _ => none
            match sNum?, eNum? with
            | some sn?, some en? =>
              (evalSliceVals t (some sv) (some ev) opt).bind (fun sliced =>
                Outcome.pure (p ++ [.slice sn? en?], sliced))
            | _, _ =>
              if opt then Outcome.empty
              else Outcome.fail (.typeError "Start and end indices of a slice must be numbers")))) :=
  rfl

@[jq_eval] theorem evalPathsWith_iter_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
    (env : Env V) (target : Expr) (opt : Bool) (v : V) :
    evalPathsWith invokeFn env (.iter target opt) v =
      (evalPathsWith invokeFn env target v).bind (fun (p, t) =>
        match JsonCarrier.view t with
        | .array elems => Outcome.ok (iterArrayPaths p 0 elems)
        | .object kvs =>
          Outcome.ok ((normalizeEntries kvs).map fun (k, val) => (p ++ [.field k], val))
        | _ =>
          if opt then Outcome.empty
          else Outcome.fail (.typeError s!"Cannot iterate over {typeName t}")) := rfl

@[jq_eval] theorem evalPathsWith_recurse_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V) (env : Env V) (v : V) :
    evalPathsWith invokeFn env (.builtin "recurse" []) v = Outcome.ok (recursePaths v) := rfl

@[jq_eval] theorem eval_builtin_path_step (env : Env V) (arg : Expr) (v : V)
    (h : env.funcs = []) :
    eval env (.builtin "path" [arg]) v =
      let res :=
        evalPathsWith (fun _ _ cEnv b val => evalFuel (defaultCallFuel - 1) cEnv b val) env arg v
      match res.error? with
      | some e => { outputs := res.outputs.map (fun (p, _) => jqPathToJson p), error? := some e }
      | none => Outcome.ok (res.outputs.map (fun (p, _) => jqPathToJson p)) := by
  cases env with
  | mk bs fs =>
    simp only at h
    subst h
    rfl

@[jq_eval] theorem evalFuel_identity_step (fuel : Nat) (env : Env V) (v : V) :
    evalFuel fuel env .identity v = Outcome.pure v := by
  cases fuel <;> rfl

@[jq_eval] theorem evalFuel_lit_step (fuel : Nat) (env : Env V) (l : Literal) (v : V) :
    evalFuel fuel env (.lit l) v = Outcome.pure (evalLiteral l) := by
  cases fuel <;> rfl

@[jq_eval] theorem evalFuel_var_step (fuel : Nat) (env : Env V) (name : String) (v : V) :
    evalFuel fuel env (.var name) v =
      match env.lookup? name with
      | some val => Outcome.pure val
      | none => Outcome.fail (.unboundVar name) := by
  cases fuel <;> rfl

@[jq_eval] theorem evalFuel_pipe_step (fuel : Nat) (env : Env V) (lhs rhs : Expr) (v : V) :
    evalFuel fuel env (.pipe lhs rhs) v =
      (evalFuel fuel env lhs v).bind (evalFuel fuel env rhs) := by
  cases fuel <;> rfl

@[jq_eval] theorem evalFuel_binOp_add_step (fuel : Nat) (env : Env V) (lhs rhs : Expr) (v : V) :
    evalFuel fuel env (.binOp .add lhs rhs) v =
      (evalFuel fuel env lhs v).bind (fun a =>
        (evalFuel fuel env rhs v).bind (fun b => evalBinOpVal .add a b)) := by
  cases fuel <;> rfl

@[jq_eval] theorem bindFuncArgsWith_nil_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V) (callerEnv calleeEnv : Env V) (v : V) :
    bindFuncArgsWith invokeFn callerEnv [] [] calleeEnv v = Outcome.pure calleeEnv := rfl

@[jq_eval] theorem bindFuncArgsWith_val_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V) (callerEnv calleeEnv : Env V)
    (vname : String) (ps : List Param) (argExpr : Expr) (rest : List Expr) (v : V) :
    bindFuncArgsWith invokeFn callerEnv (.val vname :: ps) (argExpr :: rest) calleeEnv v =
      (evalWithCall invokeFn callerEnv argExpr v).bind (fun u =>
        bindFuncArgsWith invokeFn callerEnv ps rest (calleeEnv.bind vname u) v) := rfl

@[jq_eval] theorem bindFuncArgsWith_filter_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V) (callerEnv calleeEnv : Env V)
    (pname : String) (ps : List Param) (argExpr : Expr) (rest : List Expr) (v : V) :
    bindFuncArgsWith invokeFn callerEnv (.filter pname :: ps) (argExpr :: rest) calleeEnv v =
      bindFuncArgsWith invokeFn callerEnv ps rest
        (calleeEnv.bindFilterParam pname argExpr callerEnv) v := rfl

@[jq_eval] theorem evalWithCall_lit_step
    (invokeFn : String → Nat → Env V → Expr → V → Outcome V) (env : Env V) (l : Literal) (v : V) :
    evalWithCall invokeFn env (.lit l) v = Outcome.pure (evalLiteral l) := rfl

@[jq_eval] theorem evalObjEntries_nil_step (env : Env V) (v : V)
    (partials : List (List (String × V))) :
    evalObjEntries env [] v partials =
      Outcome.ok (partials.map fun kvs => JsonCarrier.mkObject kvs) := rfl

@[jq_eval] theorem evalObjEntries_cons_lit_step (env : Env V) (k : String) (valExpr : Expr)
    (rest : List (ObjEntry Expr)) (v : V) (partials : List (List (String × V))) :
    evalObjEntries env (⟨.lit k, valExpr⟩ :: rest) v partials =
      let valRes := eval env valExpr v
      match valRes.error? with
      | some e => Outcome.fail e
      | none =>
        let nextPartials :=
          partials.flatMap fun p =>
            valRes.outputs.map fun vv =>
              setAssoc p k vv
        evalObjEntries env rest v nextPartials := by
  change (match (Outcome.pure k).error? with
    | some e => Outcome.fail e
    | none =>
      match (eval env valExpr v).error? with
      | some e => Outcome.fail e
      | none =>
        evalObjEntries env rest v
          (partials.flatMap fun p =>
            (Outcome.pure k).outputs.flatMap fun kn =>
              (eval env valExpr v).outputs.map fun vv => setAssoc p kn vv)) = _
  simp only [Outcome.pure, List.flatMap_cons, List.flatMap_nil, List.append_nil]

end EvalSteps

/-! ## `@[jq_eval]` support rules for `Outcome`, `Env`, `JsonCarrier`, and helpers -/

attribute [jq_eval]
  Outcome.ok Outcome.pure Outcome.empty Outcome.fail
  Outcome.append Outcome.flatMapList Outcome.bind Outcome.suppressError
  Env.empty Env.lookup? Env.bind Env.extend Env.bindFunc Env.bindFilterParam Env.lookupFunc?
  runReduceEnvs runReduceLoop runForeachEnvs runForeachLoop
  PathSeg.toJson PathSeg.ofJson? PathSeg.cmp PathSeg.cmpOptNum jqPathToJson jqPathOfJson?
  sliceBounds spliceList
  cmpJqPath insertPathDesc sortPathsDesc setListAt removeListAt removeAssoc
  getPath setPath delPath delPaths delPaths.go
  applyPipeUpdates applySetPaths applyBinUpdatePaths applyDefinedOrPaths iterArrayPaths
  recursePathsFuel recurseArrayPathsFuel recurseObjPathsFuel recursePaths recurseValues
  runRecurse1 runRecurse2
  evalFormat formatText formatJson formatJsonFuel formatJsonListFuel formatJsonObjFuel
  formatNum formatJsonString htmlEscape
  Option.getD
  evalLiteral isFalsy typeName typeRank
  indexField indexInt indexByValue evalIterVal evalSliceVals evalBinOpVal evalNullaryBuiltin
  clampSliceBound sliceList repeatString
  setAssoc normalizeEntries lookupAssoc hasAssoc
  sortStrings insertStringSorted sortEntries insertEntrySorted
  compareVal compareValFuel compareListFuel compareStringLists eqVal defaultValueDepth
  Num.ofInt Num.ofNat Num.neg Num.abs Num.scalePow10 Num.cmp Num.equiv
  Num.add Num.sub Num.mul Num.div? Num.divFracLoop Num.defaultDivPrecision Num.mod?
  Num.truncInt Num.floorInt Num.ceilInt
  splitStringOn splitStringOn.go dropPrefixChars
  LawfulJsonCarrier.view_mkNull LawfulJsonCarrier.view_mkBool
  LawfulJsonCarrier.view_mkString LawfulJsonCarrier.view_mkArray

@[jq_eval] theorem treeRfc_view_mkNull_eval :
    JsonCarrier.view (JsonCarrier.mkNull (V := Silmaril.Formats.Json.Tree.Rfc)) = .null := rfl

@[jq_eval] theorem treeRfc_view_mkBool_eval (b : Bool) :
    JsonCarrier.view (JsonCarrier.mkBool (V := Silmaril.Formats.Json.Tree.Rfc) b) = .bool b := rfl

@[jq_eval] theorem treeRfc_view_mkNumber_eval (n : Num) :
    JsonCarrier.view (JsonCarrier.mkNumber (V := Silmaril.Formats.Json.Tree.Rfc) n) =
      .number (Num.ofDecimal (Num.toDecimal n)) := rfl

@[jq_eval] theorem treeRfc_view_mkArray_eval (xs : List Silmaril.Formats.Json.Tree.Rfc) :
    JsonCarrier.view (JsonCarrier.mkArray (V := Silmaril.Formats.Json.Tree.Rfc) xs) =
      .array xs := rfl

@[jq_eval] theorem leanJson_view_mkNumber_eval (n : Num) :
    JsonCarrier.view (JsonCarrier.mkNumber (V := Lean.Json) n) =
      .number (Num.ofLeanJsonNumber (Num.toLeanJsonNumber n)) := rfl

/-! ## Kernel-checked `jq_eval` tactic -/

/-- Evaluate a `jq` query goal in the Lean kernel using the extensible `@[jq_eval]` simp set
(plus optional caller-supplied lemmas such as cached `eval` or `ParsedQuery.run_eq` theorems).
Uses standard axioms only (no unverified native reduction). -/
syntax "jq_eval" : tactic
syntax "jq_eval" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| jq_eval) =>
    `(tactic| (
      simp only [jq_eval,
        List.map, List.foldl, List.flatMap, List.append, List.nil_append, List.cons_append,
        List.append_nil, List.filter, List.any, List.find?, List.length, List.reverse,
        List.getLast?, List.range, List.drop, List.take,
        Option.map, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.or_true, Bool.or_false, ite_true, ite_false, beq_self_eq_true]
      <;> first | rfl | decide | skip))
  | `(tactic| jq_eval [ $lems,* ]) =>
    `(tactic| (
      simp only [jq_eval, $lems,*,
        List.map, List.foldl, List.flatMap, List.append, List.nil_append, List.cons_append,
        List.append_nil, List.filter, List.any, List.find?, List.length, List.reverse,
        List.getLast?, List.range, List.drop, List.take,
        Option.map, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.or_true, Bool.or_false, ite_true, ite_false, beq_self_eq_true]
      <;> first | rfl | decide | skip))

end Silmaril.Formats.Jq
