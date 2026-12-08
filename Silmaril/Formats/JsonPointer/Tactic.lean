module

public import Silmaril.Formats.JsonPointer.Defs
public import Silmaril.Formats.JsonPointer.Simp
public import Silmaril.Formats.JsonPointer.Syntax

/-!
# Kernel-checked `json_pointer_eval` tactic, cache theorems, and opt-in extension hooks

Provides:
1. **Parse-cache theorems** (`resolveStr_of_parse`, `ParsedPointer.resolveStr_eq`,
   `resolveUriFragment_of_parse`, `ParsedUriFragment.resolveUriFragment_eq`,
   `resolveJsonString_of_parse`, `ParsedJsonStringPointer.resolveJsonString_eq`) so
   compile-time certified pointers (`jptr_cert"..."`, `jptr_frag_cert"..."`,
   `jptr_str_cert"..."`) bypass reparsing in downstream proofs.
2. **Evaluation-cache theorems** (`resolveAux_append_ok`, `resolveAux_append_error`,
   `resolve_append_cached`, `resolve_append_error_cached`, `resolve_push_cached`) so
   prefix resolutions can be proved once and reused across deeper paths.
3. **Extensible `@[json_pointer_eval]` simp set** and **kernel-checked `json_pointer_eval`
   tactic** (`json_pointer_eval` and `json_pointer_eval [h1, h2, ...]`). Downstream
   modules and custom `JsonPointerView` carriers can opt in by tagging view equations
   or cached evaluation lemmas with `@[json_pointer_eval]`. Uses standard axioms only.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

universe u

/-! ## Parse-cache theorems -/

/-- Lift a `ResolveError` result into `DocumentError`. -/
def liftResolve {V : Type u} : Except ResolveError V → Except DocumentError V
  | .ok v => .ok v
  | .error e => .error (.resolve e)

@[json_pointer_eval] theorem liftResolve_ok {V : Type u} (v : V) :
    liftResolve (.ok v) = .ok v := rfl

@[json_pointer_eval] theorem liftResolve_error {V : Type u} (e : ResolveError) :
    liftResolve (V := V) (.error e) = .error (.resolve e) := rfl

/-- If `parse src = .ok ptr` is cached, `resolveStr doc src` bypasses `parse`. -/
theorem resolveStr_of_parse {V : Type u} [JsonPointerView V] {src : String} {ptr : JsonPointer}
    (hp : parse src = .ok ptr) (doc : V) :
    resolveStr doc src = liftResolve (resolve doc ptr) := by
  unfold resolveStr liftResolve
  rw [hp]
  rfl

/-- A kernel-certified `ParsedPointer` (`jptr_cert"..."`) supplies its cached parse to
`resolveStr`. -/
theorem ParsedPointer.resolveStr_eq {V : Type u} [JsonPointerView V]
    (p : ParsedPointer) (doc : V) :
    resolveStr doc p.source = liftResolve (resolve doc p.pointer) :=
  resolveStr_of_parse p.parse_eq doc

/-- If `parseUriFragment src = .ok ptr` is cached, `resolveUriFragment doc src` bypasses
fragment parsing. -/
theorem resolveUriFragment_of_parse {V : Type u} [JsonPointerView V]
    {src : String} {ptr : JsonPointer}
    (hp : parseUriFragment src = .ok ptr) (doc : V) :
    resolveUriFragment doc src = liftResolve (resolve doc ptr) := by
  unfold resolveUriFragment liftResolve
  rw [hp]
  rfl

/-- A kernel-certified `ParsedUriFragment` (`jptr_frag_cert"..."`) supplies its cached parse
to `resolveUriFragment`. -/
theorem ParsedUriFragment.resolveUriFragment_eq {V : Type u} [JsonPointerView V]
    (p : ParsedUriFragment) (doc : V) :
    resolveUriFragment doc p.source = liftResolve (resolve doc p.pointer) :=
  resolveUriFragment_of_parse p.parse_eq doc

/-- If `parseJsonStringLiteral src = .ok ptr` is cached, `resolveJsonString doc src` bypasses
JSON string literal parsing. -/
theorem resolveJsonString_of_parse {V : Type u} [JsonPointerView V]
    {src : String} {ptr : JsonPointer}
    (hp : parseJsonStringLiteral src = .ok ptr) (doc : V) :
    resolveJsonString doc src = liftResolve (resolve doc ptr) := by
  unfold resolveJsonString liftResolve
  rw [hp]
  rfl

/-- A kernel-certified `ParsedJsonStringPointer` (`jptr_str_cert"..."`) supplies its cached
parse to `resolveJsonString`. -/
theorem ParsedJsonStringPointer.resolveJsonString_eq {V : Type u} [JsonPointerView V]
    (p : ParsedJsonStringPointer) (doc : V) :
    resolveJsonString doc p.source = liftResolve (resolve doc p.pointer) :=
  resolveJsonString_of_parse p.parse_eq doc

/-! ## Prefix / evaluation-cache theorems -/

/-- Reuse a cached prefix evaluation `resolveAux step v p = .ok mid` inside `p ++ q`. -/
theorem resolveAux_append_ok {V : Type u} [JsonPointerView V] :
    ∀ (p q : List String) (step : Nat) (v mid : V),
      resolveAux step v p = .ok mid →
      resolveAux step v (p ++ q) = resolveAux (step + p.length) mid q
  | [], q, step, v, mid, h => by
    simp only [resolveAux, Except.ok.injEq] at h
    subst h
    simp
  | tok :: rest, q, step, v, mid, h => by
    simp only [List.cons_append, resolveAux, Bind.bind, Except.bind] at h ⊢
    cases hstep : resolveStep step v tok with
    | error e =>
      rw [hstep] at h
      cases h
    | ok next =>
      rw [hstep] at h
      have ih := resolveAux_append_ok rest q (step + 1) next mid h
      simp only [List.length_cons]
      have hidx : step + 1 + rest.length = step + (rest.length + 1) := by omega
      rw [← hidx]
      exact ih

/-- Reuse a cached prefix failure `resolveAux step v p = .error e` inside `p ++ q`. -/
theorem resolveAux_append_error {V : Type u} [JsonPointerView V] :
    ∀ (p q : List String) (step : Nat) (v : V) (e : ResolveError),
      resolveAux step v p = .error e →
      resolveAux step v (p ++ q) = .error e
  | [], _, _, _, _, h => by
    simp only [resolveAux] at h
    cases h
  | tok :: rest, q, step, v, e, h => by
    simp only [List.cons_append, resolveAux, Bind.bind, Except.bind] at h ⊢
    cases hstep : resolveStep step v tok with
    | error err =>
      rw [hstep] at h
      exact h
    | ok next =>
      rw [hstep] at h
      exact resolveAux_append_error rest q (step + 1) next e h

/-- Reuse a cached prefix resolution `resolve doc p = .ok mid` when resolving `p.append q`. -/
theorem resolve_append_cached {V : Type u} [JsonPointerView V] {doc mid : V}
    {p q : JsonPointer} (h : resolve doc p = .ok mid) :
    resolve doc (p.append q) = resolveAux p.tokens.length mid q.tokens := by
  unfold resolve JsonPointer.append
  simpa using resolveAux_append_ok p.tokens q.tokens 0 doc mid h

/-- Reuse a cached prefix failure `resolve doc p = .error e` when resolving `p.append q`. -/
theorem resolve_append_error_cached {V : Type u} [JsonPointerView V] {doc : V}
    {p q : JsonPointer} {e : ResolveError} (h : resolve doc p = .error e) :
    resolve doc (p.append q) = .error e := by
  unfold resolve JsonPointer.append
  exact resolveAux_append_error p.tokens q.tokens 0 doc e h

/-- Reuse a cached prefix resolution `resolve doc p = .ok mid` when resolving `p.push tok`. -/
theorem resolve_push_cached {V : Type u} [JsonPointerView V] {doc mid : V}
    {p : JsonPointer} (tok : String) (h : resolve doc p = .ok mid) :
    resolve doc (p.push tok) = resolveStep p.tokens.length mid tok := by
  have h1 : resolve doc (p.append (JsonPointer.ofTokens [tok])) =
      resolveAux p.tokens.length mid [tok] :=
    resolve_append_cached h
  change resolve doc (p.append (JsonPointer.ofTokens [tok])) = _
  rw [h1]
  simp only [resolveAux, Bind.bind, Except.bind]
  cases resolveStep p.tokens.length mid tok <;> rfl

/-! ## `@[json_pointer_eval]` single-step unfolding rules -/

section EvalSteps

variable {V : Type u} [JsonPointerView V]

@[json_pointer_eval] theorem resolve_root_step (doc : V) :
    resolve doc JsonPointer.root = .ok doc := rfl

@[json_pointer_eval] theorem resolve_ofTokens_nil (doc : V) :
    resolve doc (JsonPointer.ofTokens []) = .ok doc := rfl

@[json_pointer_eval] theorem resolve_mk_eq (doc : V) (tokens : List String) :
    resolve doc ⟨tokens⟩ = resolveAux 0 doc tokens := rfl

@[json_pointer_eval] theorem resolveAux_nil (step : Nat) (v : V) :
    resolveAux step v [] = .ok v := rfl

@[json_pointer_eval] theorem resolveAux_cons (step : Nat) (v : V)
    (tok : String) (rest : List String) :
    resolveAux step v (tok :: rest) =
      match resolveStep step v tok with
      | .ok next => resolveAux (step + 1) next rest
      | .error e => .error e := by
  simp only [resolveAux, Bind.bind, Except.bind]
  cases resolveStep step v tok <;> rfl

@[json_pointer_eval] theorem resolveStep_eq_object (step : Nat) (v : V) (tok : String)
    (members : List (String × V)) (hv : JsonPointerView.view v = .object members) :
    resolveStep step v tok =
      match lookupMembers members tok with
      | .unique val => .ok val
      | .missing => .error (.missingMember step tok)
      | .duplicate count => .error (.duplicateMember step tok count) := by
  unfold resolveStep
  rw [hv]
  rfl

@[json_pointer_eval] theorem resolveStep_eq_array (step : Nat) (v : V) (tok : String)
    (elems : Array V) (hv : JsonPointerView.view v = .array elems) :
    resolveStep step v tok =
      match parseArrayToken tok with
      | .error e => .error (.invalidArrayIndex step tok e)
      | .ok .afterLast => .error (.afterLastArrayElement step)
      | .ok (.index idx) =>
        if h : idx < elems.size then .ok elems[idx]
        else .error (.arrayIndexOutOfBounds step idx elems.size) := by
  unfold resolveStep
  rw [hv]
  rfl

@[json_pointer_eval] theorem resolveStep_eq_scalar (step : Nat) (v : V) (tok : String)
    (hv : JsonPointerView.view v = .scalar) :
    resolveStep step v tok = .error (.notAContainer step tok) := by
  unfold resolveStep
  rw [hv]

end EvalSteps

/-! ## `@[json_pointer_eval]` carrier view rules (`OrderedJson` and `Lean.Json`) -/

@[json_pointer_eval] theorem orderedJson_view_object (ms : List (String × OrderedJson)) :
    JsonPointerView.view (OrderedJson.object ms) = .object ms := rfl

@[json_pointer_eval] theorem orderedJson_view_array (xs : List OrderedJson) :
    JsonPointerView.view (OrderedJson.array xs) = .array xs.toArray := rfl

@[json_pointer_eval] theorem orderedJson_view_null :
    JsonPointerView.view OrderedJson.null = .scalar := rfl

@[json_pointer_eval] theorem orderedJson_view_bool (b : Bool) :
    JsonPointerView.view (OrderedJson.bool b) = .scalar := rfl

@[json_pointer_eval] theorem orderedJson_view_number (s : String) :
    JsonPointerView.view (OrderedJson.number s) = .scalar := rfl

@[json_pointer_eval] theorem orderedJson_view_str (s : String) :
    JsonPointerView.view (OrderedJson.str s) = .scalar := rfl

@[json_pointer_eval] theorem leanJson_view_obj (kvs : Std.TreeMap.Raw String Lean.Json compare) :
    JsonPointerView.view (Lean.Json.obj kvs) = .object kvs.toList := rfl

@[json_pointer_eval] theorem leanJson_view_arr (elems : Array Lean.Json) :
    JsonPointerView.view (Lean.Json.arr elems) = .array elems := rfl

@[json_pointer_eval] theorem leanJson_view_null :
    JsonPointerView.view Lean.Json.null = .scalar := rfl

@[json_pointer_eval] theorem leanJson_view_bool (b : Bool) :
    JsonPointerView.view (Lean.Json.bool b) = .scalar := rfl

@[json_pointer_eval] theorem leanJson_view_num (n : Lean.JsonNumber) :
    JsonPointerView.view (Lean.Json.num n) = .scalar := rfl

@[json_pointer_eval] theorem leanJson_view_str (s : String) :
    JsonPointerView.view (Lean.Json.str s) = .scalar := rfl

attribute [json_pointer_eval]
  JsonPointer.root JsonPointer.ofTokens JsonPointer.isEmpty JsonPointer.length
  JsonPointer.push JsonPointer.append JsonPointer.parent? JsonPointer.last?
  ValueView.kind kind objectMembers? arrayElements?
  lookupMembers lookupObject lookupArray
  resolveStep parseArrayToken parseDigitsAux

/-! ## Kernel-checked `json_pointer_eval` tactic -/

/-- Evaluate a JSON Pointer goal in the Lean kernel using the extensible
`@[json_pointer_eval]` simp set (plus optional caller-supplied lemmas such as
`ParsedPointer.resolveStr_eq` or cached prefix theorems). Uses standard axioms only. -/
syntax "json_pointer_eval" : tactic
syntax "json_pointer_eval" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| json_pointer_eval) =>
    `(tactic| (
      simp only [json_pointer_eval,
        List.map, List.filter, List.append, List.nil_append, List.cons_append,
        List.append_nil, List.length, List.reverse, List.getLast?,
        Option.map, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.or_true, Bool.or_false, ite_true, ite_false, dite_true, dite_false,
        beq_self_eq_true]
      <;> first | rfl | decide | skip))
  | `(tactic| json_pointer_eval [ $lems,* ]) =>
    `(tactic| (
      simp only [json_pointer_eval, $lems,*,
        List.map, List.filter, List.append, List.nil_append, List.cons_append,
        List.append_nil, List.length, List.reverse, List.getLast?,
        Option.map, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.or_true, Bool.or_false, ite_true, ite_false, dite_true, dite_false,
        beq_self_eq_true]
      <;> first | rfl | decide | skip))

end Silmaril.Formats.JsonPointer
