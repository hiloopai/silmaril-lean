module

public import Silmaril.Formats.JsonSchema.Defs

/-!
# Annotation results and `unevaluatedItems` / `unevaluatedProperties`

JSON Schema 2020-12 Core §11 defines `unevaluatedItems` and `unevaluatedProperties` through
annotation results (Core §7.7). This module computes exactly the annotations those two keywords
read: for an instance location, the array indices and the object member names that a
*successful* evaluation has evaluated (`Ann`).

Every keyword produces an `Answer`, which is a validity verdict and the annotations it
contributes. Annotations of a failing schema are dropped (Core §7.7.1.2): a schema whose verdict
is `false` contributes the empty annotation.

| Keyword | Annotation at this instance location (`annRule`) |
| --- | --- |
| `properties` | the member names it applies to (Core §10.3.2.1) |
| `patternProperties` | the member names some pattern matches (§10.3.2.2) |
| `additionalProperties` | the member names it applies to (§10.3.2.3) |
| `prefixItems` | the indices it applies to (§10.3.1.1) |
| `items` | the indices after `prefixItems` (§10.3.1.2) |
| `contains` | the indices whose item validates (§10.3.1.3) |
| `allOf`, `anyOf`, `oneOf`, `dependentSchemas`, `$ref` | the union of the annotations of the *successful* subschemas; all branches are evaluated for this (§10.2, §8.2.3.1) |
| `if`/`then`/`else` | `if` and `then` when `if` succeeds; otherwise `else` (§10.2.2); `if` alone contributes `if`'s annotations when it succeeds |
| `not` | nothing (§10.2.1.4) |
| `unevaluatedProperties` | the member names it applies to: those no adjacent keyword or successful in-place subschema evaluated (§11.3) |
| `unevaluatedItems` | the indices it applies to, chosen in the same way (§11.2) |
| all other keywords | nothing |

In a schema object, `unevaluatedItems` and `unevaluatedProperties` are evaluated after all other
keywords of the object and see the union of their annotations (Core §11.1). Annotations reach
them through successful in-place applicators and references, never across instance locations.

`evalA` iterates `stepA` with fuel, like `eval`. Its validity component short-circuits as
`Verdict.early` does. Its annotation component is `none` until every subschema it depends on is
decided. `Thms.eval_le_evalA` proves that `evalA` decides every verdict that `eval` decides, the
same way, at the same fuel.

Not modelled here:
* Dynamic scope itself: `Load` resolves every `$dynamicRef` to a static target per dynamic
  context (`Load.Dyn`), so annotations flow through it exactly as through `$ref`.
* Annotation *values* and the output formats of Core §12. Only the evaluated-location sets that
  §11 needs are computed; titles, defaults and other annotation values are not collected or
  reported.
* `contentSchema` evaluation, and format annotations as values.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.Annotation

open Silmaril.Formats.JsonSchema

/-- Evaluated member names and array indices at one instance location. -/
structure Ann where
  props : List String
  items : List Nat
  deriving DecidableEq, Repr

def Ann.empty : Ann := ⟨[], []⟩
def Ann.union (a b : Ann) : Ann := ⟨a.props ++ b.props, a.items ++ b.items⟩

/-- A validity verdict and the annotations produced, each `none` while undecided. -/
abbrev Answer := Option Bool × Option Ann

/-- The union of annotations, once all are known. -/
def unionAll (xs : List (Option Ann)) : Option Ann :=
  (xs.mapM id).map fun as => as.foldr Ann.union Ann.empty

/-- How a keyword's annotations depend on its subschema answers. -/
inductive AnnRule where
  /-- Annotations that do not depend on the answers. -/
  | const (ann : Option Ann)
  /-- The union over the subschemas that succeed. -/
  | union
  /-- Answers `[if, then, else]`: `if ∪ then` when `if` succeeds, else `else`. -/
  | cond
  /-- Answer `[if]` for an `if` without `then`/`else`: `if`'s annotations when it succeeds. -/
  | ifOnly
  /-- `contains`: the `i`-th answer is about index `idx[i]`; the indices that succeed. -/
  | indices (idx : List Nat)

/-- The annotations of one subschema answer when it is counted only on success. -/
def onSuccess : Answer → Option Ann
  | (some true, a) => a
  | (some false, _) => some Ann.empty
  | (none, _) => none

def AnnRule.apply : AnnRule → List Answer → Option Ann
  | .const a, _ => a
  | .union, as => unionAll (as.map onSuccess)
  | .cond, [(c, ca), (_, ta), (_, ea)] =>
    match c with
    | some true => unionAll [ca, ta]
    | some false => ea
    | none => none
  | .cond, _ => some Ann.empty
  | .ifOnly, [a] => onSuccess a
  | .ifOnly, _ => some Ann.empty
  | .indices idx, as => unionAll ((idx.zip as).map fun p =>
      match p.2.1 with
      | some true => some ⟨[], [p.1]⟩
      | some false => some Ann.empty
      | none => none)

/-- `List.range` from `lo` to `hi - 1`. -/
def span (lo hi : Nat) : List Nat := (List.range (hi - lo)).map (lo + ·)

section
variable {L : Type}

/-- The annotation rule of a keyword other than `unevaluated*`, on instance `v`. -/
def annRule (D : Dialect L) (siblings : List Keyword) : Keyword → Inst L → AnnRule
  | .properties ps, .object ms =>
    .const (some ⟨(ps.filter fun p => Inst.hasKey ms p.1).map (·.1), []⟩)
  | .patternProperties ps, .object ms =>
    .const ((ms.mapM fun m => (patternHit D ps m.1).map fun h => if h then [m.1] else []).map
      fun names => ⟨names.flatten, []⟩)
  | .additionalProperties _, .object ms =>
    .const ((ms.mapM fun m => (patternHit D (siblingPatterns siblings) m.1).map fun h =>
        if h || (siblingProperties siblings).any (·.1 == m.1) then [] else [m.1]).map
      fun names => ⟨names.flatten, []⟩)
  | .prefixItems ss, .array xs => .const (some ⟨[], span 0 (min ss.length xs.length)⟩)
  | .items _, .array xs => .const (some ⟨[], span (siblingPrefix siblings) xs.length⟩)
  | .contains _, .array xs => .indices (span 0 xs.length)
  | .allOf _, _ | .anyOf _, _ | .oneOf _, _ | .ref _, _ => .union
  | .dependentSchemas _, .object _ => .union
  | .ifSchema _, _ => .cond
  | _, _ => .const (some Ann.empty)

def isUnevaluated : Keyword → Bool
  | .unevaluatedItems _ | .unevaluatedProperties _ => true
  | _ => false

variable [DecidableEq L]

/-- The plan and annotation rule of a keyword other than `unevaluated*`. An `if` without
`then`/`else` asserts nothing but still queries `if` for its annotations. -/
def planA (D : Dialect L) (defs : List (String × Schema)) (siblings : List Keyword)
    (k : Keyword) (v : Inst L) : Option (Plan L × AnnRule) :=
  match k with
  | .ifSchema s =>
    if (siblingThen siblings).isNone && (siblingElse siblings).isNone then
      some (⟨[(s, v)], .count 0 none⟩, .ifOnly)
    else (plan D defs siblings k v).map (·, .cond)
  | _ => (plan D defs siblings k v).map (·, annRule D siblings k v)

/-- The answer of a keyword other than `unevaluated*`. -/
def keywordA (D : Dialect L) (doc : Document) (answer : Schema → Inst L → Answer)
    (siblings : List Keyword) (k : Keyword) (v : Inst L) : Answer :=
  match planA D doc.defs siblings k v with
  | none => (none, none)
  | some (p, r) =>
    let as := p.queries.map fun q => answer q.1 q.2
    (Verdict.early p.verdict (as.map Prod.fst), r.apply as)

/-- The answer of `unevaluatedItems` / `unevaluatedProperties`, given the union `e` of the
annotations of the other keywords of the same schema object. -/
def unevaluatedA (answer : Schema → Inst L → Answer) (e : Option Ann) :
    Keyword → Inst L → Answer
  | .unevaluatedProperties s, .object ms =>
    match e with
    | none => (none, none)
    | some e =>
      let rest := ms.filter fun m => !e.props.contains m.1
      (Verdict.early .all (rest.map fun m => (answer s m.2).1), some ⟨rest.map (·.1), []⟩)
  | .unevaluatedItems s, .array xs =>
    match e with
    | none => (none, none)
    | some e =>
      let idx := (span 0 xs.length).filter fun i => !e.items.contains i
      (Verdict.early .all (idx.map fun i => (answer s (xs.getD i .null)).1), some ⟨[], idx⟩)
  | _, _ => (some true, some Ann.empty)

/-- One unfolding of the annotated semantics. -/
def stepA (D : Dialect L) (doc : Document) (answer : Schema → Inst L → Answer) :
    Schema → Inst L → Answer
  | .bool b, _ => (some b, some Ann.empty)
  | .obj ks, v =>
    let e := unionAll ((ks.filter fun k => !isUnevaluated k).map fun k =>
      (keywordA D doc answer ks k v).2)
    let res := ks.map fun k =>
      if isUnevaluated k then unevaluatedA answer e k v else keywordA D doc answer ks k v
    let valid := Verdict.early .all (res.map Prod.fst)
    (valid, match valid with
      | some true => unionAll (res.map Prod.snd)
      | some false => some Ann.empty
      | none => none)

/-- `n` unfoldings of `stepA`. -/
def evalA (D : Dialect L) (doc : Document) : Nat → Schema → Inst L → Answer
  | 0 => fun _ _ => (none, none)
  | n + 1 => stepA D doc (evalA D doc n)

/-- Some fuel decides schema `s` on `v` with verdict `b` in the annotated semantics. -/
def DecidesA (D : Dialect L) (doc : Document) (s : Schema) (v : Inst L) (b : Bool) : Prop :=
  ∃ n, (evalA D doc n s v).1 = some b

def ValidA (D : Dialect L) (doc : Document) (v : Inst L) : Prop := DecidesA D doc doc.root v true
def InvalidA (D : Dialect L) (doc : Document) (v : Inst L) : Prop :=
  DecidesA D doc doc.root v false

/-- The checker of the annotated semantics. -/
def validateA (D : Dialect L) (doc : Document) (fuel : Nat) (v : Inst L) : Option Bool :=
  (evalA D doc fuel doc.root v).1

end

end Silmaril.Formats.JsonSchema.Annotation
