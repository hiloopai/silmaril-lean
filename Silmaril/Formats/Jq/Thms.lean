module

public import Silmaril.Formats.Jq.Defs
import Silmaril.Proofs.Formats.Jq.Laws

/-!
# Theorems for `Silmaril.Formats.Jq`

Public algebraic, semantic, carrier, and parser-precedence laws for the `jq` 1.8.1
query-language core.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Formats.Jq

/-! ## `Outcome` monoid and bind laws -/

theorem Outcome.append_empty_left {V : Type} (a : Outcome V) :
    Outcome.empty.append a = a :=
  Silmaril.Proofs.Formats.Jq.append_empty_left a

theorem Outcome.append_empty_right {V : Type} (a : Outcome V) :
    a.append Outcome.empty = a :=
  Silmaril.Proofs.Formats.Jq.append_empty_right a

theorem Outcome.append_assoc {V : Type} (a b c : Outcome V) :
    (a.append b).append c = a.append (b.append c) :=
  Silmaril.Proofs.Formats.Jq.append_assoc a b c

theorem Outcome.bind_pure_left {V W : Type} (x : V) (f : V → Outcome W) :
    (Outcome.pure x).bind f = f x :=
  Silmaril.Proofs.Formats.Jq.bind_pure_left x f

theorem Outcome.bind_pure_right {V : Type} (a : Outcome V) :
    a.bind Outcome.pure = a :=
  Silmaril.Proofs.Formats.Jq.bind_pure_right a

theorem Outcome.bind_append {V W : Type} (a b : Outcome V) (f : V → Outcome W) :
    (a.append b).bind f = (a.bind f).append (b.bind f) :=
  Silmaril.Proofs.Formats.Jq.bind_append a b f

theorem Outcome.bind_assoc {U V W : Type} (a : Outcome U)
    (f : U → Outcome V) (g : V → Outcome W) :
    (a.bind f).bind g = a.bind (fun x => (f x).bind g) :=
  Silmaril.Proofs.Formats.Jq.bind_assoc a f g

/-! ## Carrier-generic `jq` semantic laws -/

section EvalLaws

variable {V : Type} [JsonCarrier V]

theorem eval_identity (env : Env V) (v : V) :
    eval env .identity v = Outcome.pure v := rfl

theorem eval_lit (env : Env V) (l : Literal) (v : V) :
    eval env (.lit l) v = Outcome.pure (evalLiteral l) := rfl

theorem eval_empty (env : Env V) (v : V) :
    eval env .empty v = Outcome.empty := rfl

theorem eval_pipe_identity_left (env : Env V) (q : Expr) (v : V) :
    eval env (.pipe .identity q) v = eval env q v :=
  Outcome.bind_pure_left v (eval env q)

theorem eval_pipe_identity_right (env : Env V) (p : Expr) (v : V) :
    eval env (.pipe p .identity) v = eval env p v :=
  Outcome.bind_pure_right (eval env p v)

theorem eval_pipe_assoc (env : Env V) (p q r : Expr) (v : V) :
    eval env (.pipe (.pipe p q) r) v = eval env (.pipe p (.pipe q r)) v :=
  Outcome.bind_assoc (eval env p v) (eval env q) (eval env r)

theorem eval_pipe_empty_left (env : Env V) (q : Expr) (v : V) :
    eval env (.pipe .empty q) v = Outcome.empty := rfl

theorem eval_comma_assoc (env : Env V) (p q r : Expr) (v : V) :
    eval env (.comma (.comma p q) r) v = eval env (.comma p (.comma q r)) v :=
  Outcome.append_assoc (eval env p v) (eval env q v) (eval env r v)

theorem eval_pipe_comma_left (env : Env V) (p q r : Expr) (v : V) :
    eval env (.pipe (.comma p q) r) v =
      (eval env (.pipe p r) v).append (eval env (.pipe q r) v) :=
  Outcome.bind_append (eval env p v) (eval env q v) (eval env r)

theorem eval_optional_error_none (env : Env V) (e : Expr) (v : V) :
    (eval env (.optional e) v).error? = none := rfl

theorem eval_optional_outputs (env : Env V) (e : Expr) (v : V) :
    (eval env (.optional e) v).outputs = (eval env e v).outputs := rfl

theorem eval_array_empty (env : Env V) (v : V) :
    eval env (.array none) v = Outcome.pure (JsonCarrier.mkArray []) := rfl

theorem eval_array_some (env : Env V) (e : Expr) (v : V) :
    eval env (.array (some e)) v =
      match (eval env e v).error? with
      | some err => Outcome.fail err
      | none => Outcome.pure (JsonCarrier.mkArray (eval env e v).outputs) := rfl

theorem eval_array_ok (env : Env V) (e : Expr) (v : V) (xs : List V)
    (h : eval env e v = Outcome.ok xs) :
    eval env (.array (some e)) v = Outcome.pure (JsonCarrier.mkArray xs) := by
  rw [eval_array_some, h]; rfl

theorem eval_field_eq (env : Env V) (target : Expr) (k : String) (opt : Bool) (v : V) :
    eval env (.field target k opt) v = (eval env target v).bind (fun t => indexField t k opt) := rfl

theorem eval_field_null [LawfulJsonCarrier V] (env : Env V) (k : String) (opt : Bool) :
    eval env (.field .identity k opt) JsonCarrier.mkNull =
      Outcome.pure JsonCarrier.mkNull := by
  rw [eval_field_eq, eval_identity, Outcome.bind_pure_left]
  simp [indexField, LawfulJsonCarrier.view_mkNull]

theorem eval_select_eq (env : Env V) (pred : Expr) (v : V) :
    eval env (.select pred) v =
      (eval env pred v).bind (fun b => if isFalsy b then Outcome.empty else Outcome.pure v) := rfl

theorem eval_select_true [LawfulJsonCarrier V] (env : Env V) (v : V) :
    eval env (.select (.lit (.bool true))) v = Outcome.pure v := by
  rw [eval_select_eq, eval_lit, Outcome.bind_pure_left]
  simp [evalLiteral, isFalsy, LawfulJsonCarrier.view_mkBool]

theorem eval_select_false [LawfulJsonCarrier V] (env : Env V) (v : V) :
    eval env (.select (.lit (.bool false))) v = Outcome.empty := by
  rw [eval_select_eq, eval_lit, Outcome.bind_pure_left]
  simp [evalLiteral, isFalsy, LawfulJsonCarrier.view_mkBool]

theorem eval_select_null [LawfulJsonCarrier V] (env : Env V) (v : V) :
    eval env (.select (.lit .null)) v = Outcome.empty := by
  rw [eval_select_eq, eval_lit, Outcome.bind_pure_left]
  simp [evalLiteral, isFalsy, LawfulJsonCarrier.view_mkNull]

theorem eval_bind_var_eq (env : Env V) (valExpr : Expr) (name : String) (body : Expr) (v : V) :
    eval env (.bind valExpr [.var name] body) v =
      (eval env valExpr v).bind (fun u => eval (env.bind name u) body v) := rfl

theorem eval_bind_var_identity (env : Env V) (name : String) (v : V) :
    eval env (.bind .identity [.var name] (.var name)) v = Outcome.pure v := by
  rw [eval_bind_var_eq, eval_identity, Outcome.bind_pure_left]
  change (match (env.bind name v).lookup? name with
    | some val => Outcome.pure val
    | none => Outcome.fail (.unboundVar name)) = Outcome.pure v
  simp [Env.bind, Env.lookup?]

theorem eval_bind_preserves_dot (env : Env V) (e : Expr) (name : String) (v : V) :
    eval env (.bind e [.var name] .identity) v =
      (eval env e v).bind (fun _ => Outcome.pure v) := rfl

theorem eval_reduce_var_eq (env : Env V) (source : Expr) (name : String)
    (init update : Expr) (v : V) :
    eval env (.reduce source [.var name] init update) v =
      (eval env init v).bind (fun acc0 =>
        let srcRes := eval env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          runReduceLoop (fun u => Outcome.pure (env.bind name u))
            (fun env' acc => eval env' update acc) srcRes.outputs acc0) := rfl

theorem eval_reduce_empty_source (env : Env V) (name : String)
    (init update : Expr) (v : V) :
    eval env (.reduce .empty [.var name] init update) v = eval env init v := by
  rw [eval_reduce_var_eq, eval_empty]
  exact Outcome.bind_pure_right (eval env init v)

theorem eval_foreach_var_none_eq (env : Env V) (source : Expr) (name : String)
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

theorem eval_foreach_empty_source (env : Env V) (name : String)
    (init update : Expr) (v : V) :
    eval env (.foreach .empty [.var name] init update none) v =
      (eval env init v).bind (fun _ => Outcome.empty) := by
  rw [eval_foreach_var_none_eq, eval_empty]
  rfl

theorem getPath_nil (v : V) : getPath v [] = Outcome.pure v := rfl

theorem setPath_nil (v newVal : V) : setPath v [] newVal = Outcome.pure newVal := rfl

theorem delPath_nil (v : V) : delPath v [] = Outcome.pure JsonCarrier.mkNull := rfl

theorem delPaths_nil (v : V) : delPaths v [] = Outcome.pure v := rfl

theorem getPath_slice_null [LawfulJsonCarrier V] (s? e? : Option Num) :
    getPath (JsonCarrier.mkNull (V := V)) [.slice s? e?] = Outcome.pure JsonCarrier.mkNull := by
  simp [getPath, LawfulJsonCarrier.view_mkNull]

theorem setPath_slice_string_err [LawfulJsonCarrier V] (s : String) (s? e? : Option Num)
    (newVal : V) :
    setPath (JsonCarrier.mkString (V := V) s) [.slice s? e?] newVal =
      Outcome.fail (.typeError "Cannot update string slices") := by
  simp [setPath, LawfulJsonCarrier.view_mkString]

theorem delPath_slice_string_err [LawfulJsonCarrier V] (s : String) (s? e? : Option Num) :
    delPath (JsonCarrier.mkString (V := V) s) [.slice s? e?] =
      Outcome.fail (.typeError "Cannot delete fields from string") := by
  simp [delPath, LawfulJsonCarrier.view_mkString]

theorem eval_label_break_self (env : Env V) (name : String) (v : V) :
    eval env (.label name (.breakLabel name)) v = Outcome.empty := by
  change (if (name == name) = true then Outcome.ok [] else Outcome.fail (.breakLabel name)) =
    Outcome.empty
  simp [Outcome.ok, Outcome.empty]

end EvalLaws

/-! ## Concrete `JsonCarrier` laws -/

instance instLawfulJsonCarrierLeanJson : LawfulJsonCarrier Lean.Json where
  view_mkNull := rfl
  view_mkBool _ := rfl
  view_mkString _ := rfl
  view_mkArray xs := by simp [JsonCarrier.view, JsonCarrier.mkArray]

theorem treeRfc_view_mkNull :
    JsonCarrier.view (JsonCarrier.mkNull (V := Silmaril.Formats.Json.Tree.Rfc)) = .null := rfl

theorem treeRfc_view_mkBool (b : Bool) :
    JsonCarrier.view (JsonCarrier.mkBool (V := Silmaril.Formats.Json.Tree.Rfc) b) = .bool b := rfl

theorem treeRfc_view_mkArray (xs : List Silmaril.Formats.Json.Tree.Rfc) :
    JsonCarrier.view (JsonCarrier.mkArray (V := Silmaril.Formats.Json.Tree.Rfc) xs) =
      .array xs := rfl

/-! ## Parser precedence and explicit unsupported-construct theorems -/

/-- Comma binds tighter than pipe: `.a, .b | .c` parses as `(.a, .b) | .c`. -/
theorem parse_comma_tighter_than_pipe :
    parse ".a, .b | .c" =
      .ok (.pipe (.comma (.field .identity "a" false) (.field .identity "b" false))
                 (.field .identity "c" false)) := rfl

/-- Pipe is right-associative: `.a | .b | .c` parses as `.a | (.b | .c)`. -/
theorem parse_pipe_right_assoc :
    parse ".a | .b | .c" =
      .ok (.pipe (.field .identity "a" false)
                 (.pipe (.field .identity "b" false) (.field .identity "c" false))) := rfl

/-- Comma is left-associative: `.a, .b, .c` parses as `(.a, .b), .c`. -/
theorem parse_comma_left_assoc :
    parse ".a, .b, .c" =
      .ok (.comma (.comma (.field .identity "a" false) (.field .identity "b" false))
                  (.field .identity "c" false)) := rfl

/-- Multiplication binds tighter than addition: `1 + 2 * 3` parses as `1 + (2 * 3)`. -/
theorem parse_mul_tighter_than_add :
    parse "1 + 2 * 3" =
      .ok (.binOp .add (.lit (.number (Num.ofNat 1)))
            (.binOp .mul (.lit (.number (Num.ofNat 2))) (.lit (.number (Num.ofNat 3))))) := rfl

/-- Object values (`DictExpr`) allow `|` while `,` separates entries. -/
theorem parse_object_dictExpr_pipe :
    parse "{a: .x | .y, b: .z}" =
      .ok (.object [ ⟨.lit "a", .pipe (.field .identity "x" false) (.field .identity "y" false)⟩,
                     ⟨.lit "b", .field .identity "z" false⟩ ]) := rfl

/-- Unsupported `jq` 1.8.1 constructs are explicitly rejected with `ParseError.unsupported`. -/
theorem parse_def_nullary :
    parse "def inc: . + 1; inc" =
      .ok (.defFunc "inc" []
            (.binOp .add .identity (.lit (.number (Num.ofNat 1))))
            (.builtin "inc" [])) := rfl

theorem parse_def_params :
    parse "def addn($n): . + $n; addn(3)" =
      .ok (.defFunc "addn" [.val "n"]
            (.binOp .add .identity (.var "n"))
            (.builtin "addn" [.lit (.number (Num.ofNat 3))])) := rfl

theorem parse_label_break :
    parse "label $out | (1, break $out, 2)" =
      .ok (.label "out"
            (.comma (.comma (.lit (.number (Num.ofNat 1))) (.breakLabel "out"))
              (.lit (.number (Num.ofNat 2))))) := rfl

theorem parse_as_binding :
    parse ". as $x | $x + 1" =
      .ok (.bind .identity [.var "x"]
            (.binOp .add (.var "x") (.lit (.number (Num.ofNat 1))))) := rfl

theorem parse_as_alt_destructure :
    parse ". as {a: $x} ?// [$x, $y] | [$x, $y]" =
      .ok (.bind .identity
            [ .object [.field (.lit "a") (.var "x")],
              .array [.var "x", .var "y"] ]
            (.array (some (.comma (.var "x") (.var "y"))))) := rfl

theorem parse_reduce :
    parse "reduce .[] as $x (0; . + $x)" =
      .ok (.reduce (.iter .identity false) [.var "x"]
            (.lit (.number (Num.ofNat 0)))
            (.binOp .add .identity (.var "x"))) := rfl

theorem parse_foreach :
    parse "foreach .[] as $x (0; . + $x; [., $x])" =
      .ok (.foreach (.iter .identity false) [.var "x"]
            (.lit (.number (Num.ofNat 0)))
            (.binOp .add .identity (.var "x"))
            (some (.array (some (.comma .identity (.var "x")))))) := rfl

theorem parse_update_pipe :
    parse ".a |= . + 1" =
      .ok (.update .pipe (.field .identity "a" false)
            (.binOp .add .identity (.lit (.number (Num.ofNat 1))))) := rfl

theorem parse_update_set :
    parse ".a = .b" =
      .ok (.update .set (.field .identity "a" false) (.field .identity "b" false)) := rfl

theorem parse_div_mod :
    parse "10 / 4 + 10 % 3" =
      .ok (.binOp .add
            (.binOp .div (.lit (.number (Num.ofNat 10))) (.lit (.number (Num.ofNat 4))))
            (.binOp .mod (.lit (.number (Num.ofNat 10))) (.lit (.number (Num.ofNat 3))))) := rfl

theorem parse_div_mod_assign :
    parse ".a /= 2" =
      .ok (.update .div (.field .identity "a" false) (.lit (.number (Num.ofNat 2)))) := rfl

theorem parse_recurse_dotdot :
    parse ".." = .ok (.builtin "recurse" []) := rfl

theorem parse_unsupported_module :
    parse "module {}; ." = .error (.unsupported "module directive") := rfl

theorem parse_format_json :
    parse "@json" = .ok (.builtin "@json" []) := rfl

theorem parse_string_interp :
    parse "\"x=\\(.a)\"" =
      .ok (.binOp .add (.lit (.string "x="))
            (.pipe (.field .identity "a" false) (.builtin "@text" []))) := rfl

theorem parse_format_interp :
    parse "@uri \"q=\\(.a)\"" =
      .ok (.binOp .add (.lit (.string "q="))
            (.pipe (.field .identity "a" false) (.builtin "@uri" []))) := rfl

theorem parse_unsupported_loc :
    parse "$__loc__" = .error (.unsupported "$__loc__") := rfl

end Silmaril.Formats.Jq
