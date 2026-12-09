module

public import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Portable.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # The full Wax compiler pipeline

The driver of `wax` 0.3.0 (`src/bin/main.ml`, `wax_to_wasm`/`wax_to_wat`) as one
composition of the full layer's stages:

1. `frontEnd`: parse, then specialize under `-D` (#7751, #7763).
2. `Lower.lowerModule`: elaborate with the registered lanes and lower to the text module
   (#7730, T6/T8).
3. `Resolve.module_`: resolve to the binary `Output` (#7744, T3), then validate its
   payload with the target validator (`Validate.checkModule`, T5) before anything is
   written: an invalid module is `Error.invalid`, and one the validator does not cover
   is unsupported (owner `T5`).
4. `Binary.outputBytes`: the binary (T2). Alternatively `Wat.renderModule`: WAT (#7744, T4).

A decompiler's tree (`Module DecompInfo`) enters at step 2 through `compileDecomp`, after
its width expectations are erased (`Module.mapInfo DecompInfo.erase`, contract v2).

**Errors are structured.** `Error.unsupported` marks a construct a stage does not
implement yet: the lane that owns it, or a module field. It is distinct from a
rejection (`parse`, `specialize`, `typing`) and from an internal failure of a later
stage. A candidate run (`tests/wax-full/harness.py candidate --unsupported`) counts only
`unsupported` as outside the profile; everything else is a decision to compare with
the reference.
-/

namespace Silmaril.Wasm.Wax.Full.Pipeline

open Target

/-- Why the pipeline did not produce output. -/
inductive Error where
  | parse (e : ParseError)
  | specialize (message : String)
  /-- A type error: the module is rejected, as the reference rejects it. -/
  | typing (message : String)
  /-- Not implemented yet: the owning lane or module field, and the message. -/
  | unsupported (owner : String) (message : String)
  /-- The target validator (T5, `Validate.checkModule`) rejects the emitted module:
  a lowering bug, never emitted. -/
  | invalid (message : String)
  | resolve (message : String)
  | encode (message : String)
  deriving Repr, Inhabited

/-- The markers of an unimplemented construct in the stages' messages:
- the dispatcher's "not elaborated yet: owned by the X lane" and "not lowered yet";
- a lane's "… is elaborated by the X lane", "(X lane)" or "not implemented";
- the module driver's "… not lowered yet (module lane)";
- an unexpanded `..` splice reaching the lowering (the module driver expands splices,
  so this marks a bug).

Everything else is a typing verdict. -/
def classify (message : String) : Error :=
  let has (p : String) : Bool := (message.splitOn p).length > 1
  -- The owner named in the message: "… owned by the X lane", "… by the X lane",
  -- "(X lane)".
  let after (p : String) : Option String :=
    if has p then some (((message.splitOn p).getD 1 "").takeWhile (fun c => c != ' ' && c != ')')).toString
    else none
  let owner := (after "owned by the ").orElse fun _ => (after "by the ").orElse fun _ => after "("
  if has "not elaborated yet" || has "not lowered yet" || has "not implemented" ||
      has "elaborated by the " || has "lowered by the " || has " lane)" ||
      has "reached the lowering unexpanded" then
    .unsupported (owner.getD "lane") message
  else .typing message

def Error.message : Error → String
  | .parse e => s!"{e.loc.start}-{e.loc.stop}: {e.message}"
  | .specialize m | .typing m | .resolve m | .encode m => m
  | .invalid m => s!"invalid output: {m}"
  | .unsupported o m => s!"unsupported ({o}): {m}"

/-- The language options as the stages read them. -/
def moduleOptions (o : Options) : Lower.ModuleOptions :=
  { compactImports := o.featureEnabled .compactImportSection, features := o.features }

def resolveOptions (o : Options) : Resolve.Options :=
  { compactImports := o.featureEnabled .compactImportSection }

/-- `Text_to_binary.Conditional_in_binary`. The reference types every configuration of a
module whose conditionals `-D` leaves unresolved, then refuses to emit them in binary:
such a module is always rejected for binary output. The lowering does not handle
conditionals yet, and reports the first one it meets as unsupported, owned by the
module (conditional-compilation) lane. For binary output that report is replaced by the
reference's verdict, a rejection. A type error met before the conditional is reported
as itself, also a rejection. -/
def conditionalInBinary : Error → Error
  | .unsupported "module" m =>
    if (m.splitOn "conditional").length > 1 then
      .resolve "Conditional annotations cannot be emitted to the WebAssembly binary format."
    else .unsupported "module" m
  | e => e

/-- The target validator on the resolved payload (`Validate.checkModule`, T5), before
any bytes are written: an invalid module is an `invalid` error, and a module the
validator does not cover is unsupported (owner `T5`), so nothing unvalidated is
emitted. -/
def validate (cd : Bool) (out : Output) : Except Error Unit :=
  match Validate.checkModule out.payload cd with
  | .ok => .ok ()
  | .invalid msg => .error (.invalid msg)
  | .outOfScope msg => .error (.unsupported "T5" s!"not validated: {msg}")

/-- Steps 2–3 on a parsed module, validated. -/
def toOutput (o : Options) (m : Module Loc) : Except Error Output := do
  let t ← (Lower.lowerModule m (moduleOptions o)).mapError (conditionalInBinary ∘ classify)
  let out ← (Resolve.module_ (resolveOptions o) t).mapError .resolve
  validate (Lower.customDescriptorsOn m (moduleOptions o)) out
  return out

/-- Steps 2 and 4 (WAT) on a parsed module. -/
def toWat (o : Options) (mode : Wat.Mode) (m : Module Loc) : Except Error String := do
  let t ← (Lower.lowerModule m (moduleOptions o)).mapError classify
  (Wat.renderModule mode t).mapError .encode

/-! ## Unresolved conditionals as WAT

Upstream types every configuration of a module whose conditionals `-D` leaves open, and
prints the survivors as `(@if …)` in Wax WAT (`-f wat`). With `--desugar` (plain WAT)
it refuses them. Here the configurations are enumerated (`Conditions`): the
combinations of the condition variables' regions (booleans; strings by equality with
their constants; versions in the dense order of their constants), one per distinct
vector of guard outcomes. Each is applied by rewriting every open condition to its
value and specializing (`Preprocess.specialize`), then type-checked through the whole
lowering, identical specializations once. The first failing configuration's error is
the verdict. An ill-formed condition (a variable at two kinds, an ordered string
comparison, …) is upstream's error. Too many combinations or guard outcomes is a
resource exit, reported as unsupported; this is not claimed to be where upstream
truncates its own exploration.
Only then is the unresolved module lowered, with its conditionals as `moduleIf` and
`Instr.ifAnnotation`. -/

/-- `Conditions.instrChildren`, where the owner plan also reads it. -/
abbrev instrChildren : InstrDesc Loc → List (Instr Loc) := Conditions.instrChildren


/-- The statement-level conditionals `-D` leaves open, at any depth: each condition, and
whether a branch binds with `let` directly (upstream's `let_in_conditional`). -/
partial def instrConds (i : Instr Loc) : List (Cond × Bool) :=
  let own := match i.desc with
    | .ifAnnotation c t e =>
      -- Only a binding that introduces a name; an anonymous `_ = e` (a drop) is allowed.
      let lets (b : List (Instr Loc)) := b.any fun s => match s.desc with
        | .let_ pats _ => pats.any (·.1.isSome)
        | _ => false
      [(c, lets t.desc || ((e.map (lets ·.desc)).getD false))]
    | _ => []
  own ++ (instrChildren i.desc).flatMap instrConds

/-- The statement-level conditionals of a module's function bodies and initializers. -/
partial def bodyConds (m : Module Loc) : List (Cond × Bool) :=
  m.flatMap fun f => match f.desc with
    | .func _ _ _ (_, body) _ => body.flatMap instrConds
    | .global _ _ _ init _ => instrConds init
    | .conditional _ th el => bodyConds th.desc ++ ((el.map (bodyConds ·.desc)).getD [])
    | _ => []

/-- Every condition a module leaves open, by the same traversal that applies a
configuration (`Conditions.mapModuleM`). -/
def openConds (m : Module Loc) : List Cond := Conditions.collect m

/-- A module-wide annotation inside a conditional field, as upstream reports it
(`feature_declaration_in_conditional`, `module_name_in_conditional`, from
`apply_declared_features`). It is applied to the module after `-D` specialization, as
upstream's is: a branch `-D` selects has been spliced into the top level, where its
annotation applies, and a dropped one is gone; only conditionals left open count. -/
partial def annotationInConditional (m : Module Loc) : Option String :=
  m.findSome? fun f => match f.desc with
    | .conditional _ th el => inBranch th.desc <|> (el.bind (inBranch ·.desc))
    | _ => none
where
  inBranch (fs : Module Loc) : Option String :=
    fs.findSome? fun f => match f.desc with
      | .moduleAnnotation attrs => attrs.findSome? fun a =>
        if a.name == "feature" then
          some "A '#![feature = \"…\"]' declaration states a fact about the whole module and must appear at the top level, not inside a conditional."
        else if a.name == "module" then
          some "A '#![module = \"…\"]' name annotation applies to the whole module and must appear at the top level, not inside a conditional."
        else none
      | .conditional _ th el => inBranch th.desc <|> (el.bind (inBranch ·.desc))
      | _ => none

/-- The value-type aliases a module defines under a conditional annotation, at any depth
(upstream's `conditional_alias`). -/
partial def conditionalAliasNames (m : Module Loc) : List String :=
  m.flatMap fun f => match f.desc with
    | .conditional _ th el => inside th.desc ++ ((el.map (inside ·.desc)).getD [])
    | _ => []
where
  inside (fs : Module Loc) : List String :=
    fs.flatMap fun f => match f.desc with
      | .typeAlias n _ => [n.desc]
      | .conditional _ th el => inside th.desc ++ ((el.map (inside ·.desc)).getD [])
      | _ => []

/-- Upstream's configuration-form check for struct field accesses
(`report_configuration_forms`, `Field_form`). The forms are every configuration's
(`Lower.FieldForm`), keyed by the access's source span. An access is rejected when two
of its forms name different struct types with the field at different positions: its
`struct.get` or `struct.set` of one type, which the module lowered as one would use in
every configuration, then reads or writes another field. The same position in different
types is accepted (the access is valid on the others, or validating the lowered module
reports it), and so is the same type name at different positions (a type redefined per
configuration is named, and its field resolves in each). The first rejected access in
source order is reported, among these and upstream's other configuration forms: a
literal (integer, float or `null`, a negated one reported whole) or a cast typed by a value
alias defined under a conditional annotation (`Literal_form`, `Cast_form`), rejected when
its key collects two different types.

The forms are sorted by span once (stably, so each group keeps its forms' order) and
grouped. Within a group, with `(t₀, k₀)` its first form, two forms differ in both type
and position exactly when some form differs from the first in both, or the group has
both a `(t₀, k)` with `k ≠ k₀` and a `(t, k₀)` with `t ≠ t₀` (`formsConflict`: linear,
at most three scans of the group). -/
def configurationFormError (forms : List Lower.FieldForm) (aliasForms : List Lower.AliasForm := []) :
    Option String :=
  let sorted := forms.mergeSort fun a b => a.span.1 < b.span.1 || (a.span.1 == b.span.1 && a.span.2 ≤ b.span.2)
  let field : Option ((Nat × Nat) × String) := (sorted.splitBy (·.span == ·.span)).findSome? fun
    | f :: rest =>
      if formsConflict f rest then
        some (f.span, s!"{f.span.1}-{f.span.2}: The field `{f.field}` is at a different position in the struct types this value has under different conditional annotations, so this access has no single WebAssembly form.")
      else none
    | [] => none
  let earlier (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  -- Literals and casts typed by a conditional alias: rejected when their key collects two
  -- types, reported at the earliest span recorded for it (a negated literal whole).
  let asorted := aliasForms.mergeSort fun a b => earlier a.span b.span
  let aliasErrs : List ((Nat × Nat) × String) := (asorted.splitBy (·.span == ·.span)).filterMap fun
    | f :: rest =>
      if rest.any (·.typ != f.typ) then
        let at_ := rest.foldl (fun a g => if earlier g.at_ a then g.at_ else a) f.at_
        some (at_, if f.cast
          then s!"{at_.1}-{at_.2}: This cast to the type alias `{f.aliasName}` has no single WebAssembly form: the alias stands for different types under a conditional annotation."
          else s!"{at_.1}-{at_.2}: This literal takes the type of the type alias `{f.aliasName}` and has no single WebAssembly form: the alias stands for different types under a conditional annotation.")
      else none
    | [] => none
  let all := field.toList ++ aliasErrs
  (all.foldl (fun (acc : Option ((Nat × Nat) × String)) e => match acc with
    | some a => if earlier a.1 e.1 then some a else some e
    | none => some e) none).map (·.2)
where
  /-- Whether a group (first form `f`, then `rest`) has two forms differing in both type
  and position: linear, at most three scans of `rest`. -/
  formsConflict (f : Lower.FieldForm) (rest : List Lower.FieldForm) : Bool :=
    rest.any (fun g => g.typeName != f.typeName && g.index != f.index) ||
      (rest.any (fun g => g.typeName == f.typeName && g.index != f.index) &&
       rest.any (fun g => g.typeName != f.typeName && g.index == f.index))

/-- Type-check every configuration of `m`'s open conditionals, returning the variables and
each configuration with its own isolated lowering (the specialized module lowered on its
own, as `-D` would). A `let` directly inside a surviving statement-level branch is
rejected first, as upstream rejects it. Once every configuration has type-checked, a
struct field access whose form differs between them is rejected
(`configurationFormError`), as upstream reports it after checking the configurations. -/
def checkConfigurations (o : Options) (m : Module Loc) :
    Except Error (Conditions.Vars × List (Conditions.Config × Text.Module)) := do
  if let some msg := annotationInConditional m then throw (.typing msg)
  if (bodyConds m).any (·.2) then
    throw (.typing "A let binding is not allowed inside a conditional annotation; declare the local before the conditional.")
  let conds := openConds m
  if conds.isEmpty then return ([], [])
  let vars ← (conds.foldlM Conditions.scan []).mapError .typing
  let configs ← match Conditions.configurations vars conds with
    | .ok cs => pure cs
    | .error (.budget n) => throw (.unsupported "module"
        s!"{n} region combinations exceed the enumeration budget of 262144 (resource exit, module lane)")
    | .error (.cap n) => throw (.unsupported "module"
        s!"more than 4096 distinct guard outcomes ({n} found before stopping); not explored (resource exit, module lane)")
  let mut seen : List (Module Loc × Text.Module) := []
  let mut out : List (Conditions.Config × Text.Module) := []
  -- Each distinct specialization's forms, once (a repeated one adds no new pair), one
  -- batch per specialization, latest first; flattened once, in order.
  let mut batches : List (List Lower.FieldForm) := []
  let mut aliasBatches : List (List Lower.AliasForm) := []
  let conditionalAliases := conditionalAliasNames m
  for ρ in configs do
    -- A non-empty environment makes `specialize` evaluate the now constant conditions.
    let mc ← (specialize [("<configuration>", .bool true)] (Conditions.apply vars ρ m)).mapError .specialize
    let t ← match seen.lookup mc with
      | some t => pure t
      | none => do
        let (t, _, _, fs, as) ← (Lower.lowerModuleAll mc
          { moduleOptions o with collectForms := true, conditionalAliases }).mapError classify
        seen := (mc, t) :: seen
        batches := fs :: batches
        aliasBatches := as :: aliasBatches
        pure t
    out := out ++ [(ρ, t)]
  if let some msg := configurationFormError batches.reverse.flatten aliasBatches.reverse.flatten then
    throw (.typing msg)
  return (vars, out)

/-! ## The stitched output, validated per configuration

Upstream lowers a module with open conditionals once: each branch from the run that owns
it, the code outside the branches from the primary run (`Cond_plan`). It then validates
that stitched output in every configuration, so code outside the branches that depends
on a declaration the branches make differently is rejected (`fn f() { let x = h(); }`
with `h` returning `i64` in one branch and `i32` in the other: "Type mismatch …,
reachable when not $p"). Here the combined lowering plays the stitched output's part,
and each configuration's text (its `(@if …)` resolved, `specializeText`) is resolved and
validated (`Validate.checkModule`, T5). -/

/-- A text condition as a source condition, to evaluate it in a configuration. -/
partial def ofTextCond : Text.Cond → Cond
  | .var n => .var ⟨n, ⟨0, 0⟩⟩
  | .string b => .string ⟨b, ⟨0, 0⟩⟩
  | .version a b c => .version a b c
  | .and cs => .and (cs.map ofTextCond)
  | .or cs => .or (cs.map ofTextCond)
  | .not c => .not (ofTextCond c)
  | .cmp op a b =>
    .cmp (match op with | .eq => .eq | .ne => .ne | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge)
      (ofTextCond a) (ofTextCond b)

/-- A text module with every `(@if …)` resolved by `decide`, its branch spliced in. -/
partial def specializeText (decide : Text.Cond → Bool) (m : Text.Module) : Text.Module :=
  { m with fields := fields m.fields }
where
  instrs (is : List TInstr) : List TInstr := is.flatMap instr
  instr : TInstr → List TInstr
    | .ifAnnotation c t e => if decide c then instrs t else instrs (e.getD [])
    | .block l t b => [.block l t (instrs b)]
    | .loop l t b => [.loop l t (instrs b)]
    | .if l t a b => [.if l t (instrs a) (instrs b)]
    | .tryTable l t cs b => [.tryTable l t cs (instrs b)]
    | .try l t b cs ca => [.try l t (instrs b) (cs.map fun (x, b) => (x, instrs b)) (ca.map instrs)]
    | .hinted h i => (instr i).map (.hinted h)
    | i => [i]
  fields (fs : List Text.ModuleField) : List Text.ModuleField :=
    fs.flatMap fun
      | .moduleIf c t e => if decide c then fields t else fields (e.getD [])
      | .func id ty ls b ex p => [.func id ty ls (instrs b) ex p]
      | f => [f]

/-- A heap type with its source locations erased. -/
def eraseHeap : HeapType → HeapType
  | .type_ i => .type_ (.noLoc i.desc)
  | .exact i => .exact (.noLoc i.desc)
  | h => h

/-- A value type with its source locations erased. -/
def eraseVal : ValType → ValType
  | .ref r => .ref { r with typ := eraseHeap r.typ }
  | .alias n => .alias (.noLoc n.desc)
  | t => t

/-- A function type with locations and parameter names erased: what a use is typed by. -/
def eraseFunc (t : FuncType) : FuncType :=
  { params := t.params.map fun p => .noLoc (none, eraseVal p.desc.2), results := t.results.map eraseVal }

/-- A declaration's header, with locations erased: the part a use is expected to be typed
by. `none` where it is not compared (type definitions, imports, a global whose type is
inferred): such a duplicate always counts as distinguished. -/
def declHeader : ModuleField Loc → Option String
  | .func _ t s _ _ => some s!"func {repr (t.map (·.desc))} {repr (s.map eraseFunc)}"
  | .tag _ t s _ => some s!"tag {repr (t.map (·.desc))} {repr (s.map eraseFunc)}"
  | .global _ mu (some t) _ _ => some s!"global {mu} {repr (eraseVal t)}"
  | .memory _ a _ p sh _ _ => some s!"memory {repr a} {repr p} {sh}"
  | .table _ a r _ _ _ => some s!"table {repr a} {repr (eraseVal (.ref r))}"
  | .elem _ r _ _ _ => some s!"elem {repr (eraseVal (.ref r))}"
  | .data .. => some "data"
  | .typeAlias _ t => some s!"alias {repr (eraseVal t)}"
  | _ => none

/-- The declarations a module makes (functions, globals, tags, memories, tables,
segments, types and aliases, imported ones included), each with its `declHeader`, with
conditional branches flattened. -/
partial def declarations (m : Module Loc) : List (String × Option String) :=
  m.flatMap fun f => match f.desc with
    | .func n .. | .global n .. | .tag n .. | .memory n .. | .table n .. | .elem n ..
    | .typeAlias n _ => [(n.desc, declHeader f.desc)]
    | .data (some n) .. => [(n.desc, declHeader f.desc)]
    | .type_ r => r.map ((·.desc.1.desc, none))
    | .import_ _ d => [(d.desc.id.desc, none)]
    | .importGroup _ ds => ds.map ((·.desc.id.desc, none))
    | .conditional _ th el => declarations th.desc ++ ((el.map (declarations ·.desc)).getD [])
    | _ => []

/-- Whether some name is declared more than once with different headers, or with a
declaration `declHeader` does not compare. An unproved acceptance filter for
`heuristicAdmits`: nothing shows that declarations sharing a header type every use
alike, so `lowerConditional` accepts only through `checkStitchedCommuting` as well. -/
def distinguishedDuplicate (m : Module Loc) : Bool :=
  let ds := declarations m
  ds.any fun (n, h) =>
    let hs := (ds.filter (·.1 == n)).map (·.2)
    hs.length > 1 && (hs.any (·.isNone) || hs.any (· != h))

/-- A syntactic **heuristic** admitting the combined lowering's stitching, not a checked
criterion. Upstream lowers each branch in the run that owns it and the code outside
branches in the primary run (`Cond_plan`); the combined lowering approximates that with
branch scopes and a then-first union (`Lower.branchScope`). The heuristic admits a module
where no name is declared twice with declarations a use could tell apart
(`distinguishedDuplicate`), or where the only conditional field is a single top-level one
whose then-branch some configuration selects, with no nested or statement-level
conditional. Neither shows that the owner environments are upstream's: `branchScope`,
for one, does not shadow imports. So it never makes a failure decisive, and a module it
admits is accepted only through `checkStitchedCommuting` as well. -/
def heuristicAdmits (m : Module Loc) (vars : Conditions.Vars) (configs : List Conditions.Config) : Bool :=
  if !distinguishedDuplicate m then true else
  let conditionals := m.filterMap fun f => match f.desc with
    | .conditional c th el => some (c, th, el)
    | _ => none
  match conditionals with
  | [(c, th, el)] =>
    (bodyConds m).isEmpty &&
      !(th.desc.any (·.desc matches .conditional ..)) &&
      !((el.map (·.desc.any (·.desc matches .conditional ..))).getD false) &&
      configs.any (Conditions.eval vars · c)
  | _ => false

/-- The synthesized declarative element segment, removed from an isolated lowering before
the comparison. Wax source has no declarative segments (`ElemMode` is `passive` or
`active`), so the only `.declare` field a lowering produces is the one
`Lower.synthesizedFields` appends: unnamed, `(ref func)`, listing the functions used as
values inside functions. Upstream emits it for a module without conditionals and omits
it for one with conditionals (`elem_declare`), so an isolated lowering has it and the
combined output does not. Exactly that shape is removed, and only from the isolated
side. -/
def withoutSynthesizedDeclare (m : Text.Module) : Text.Module :=
  { m with fields := m.fields.filter fun
      | .elem none ⟨false, .func⟩ _ .declare => false
      | _ => true }

/-- The stitched output validated in every configuration, and the explicit acceptance
guard, in one pass that resolves the combined output once per configuration. Each
configuration's resolved output is validated (`Resolve.module_`, then
`Validate.checkModule`); the first invalid one is the error. Otherwise the result is whether,
in every configuration, its binary equals the binary of that configuration's own
isolated lowering, without the synthesized declarative segment
(`withoutSynthesizedDeclare`).

This is a **comparison policy, not semantic equivalence**: any byte difference refuses
the module, including one from field order or encoding choices rather than a different
declaration, and equal bytes show agreement with the isolated lowerings, not with
upstream's stitched output. -/
def checkStitchedCommuting (o : Options) (m : Module Loc) (vars : Conditions.Vars)
    (lowered : List (Conditions.Config × Text.Module)) (t : Text.Module) : Except Error Bool := do
  let cd := Lower.customDescriptorsOn m (moduleOptions o)
  let mut commutes := true
  for (ρ, tρ) in lowered do
    let tm := specializeText (fun c => Conditions.eval vars ρ (ofTextCond c)) t
    let out ← (Resolve.module_ (resolveOptions o) tm).mapError fun e =>
      .typing s!"in a configuration of the conditionals: {e}"
    match Validate.checkModule out.payload cd with
    | .ok => pure ()
    | .invalid msg => throw (.typing s!"in a configuration of the conditionals: {msg}")
    | .outOfScope msg => throw (.unsupported "T5" s!"not validated: {msg}")
    if commutes then
      let own := do
        let o' ← (Resolve.module_ (resolveOptions o) (withoutSynthesizedDeclare tρ)).toOption
        (Binary.outputBytes o').toOption
      commutes := match (Binary.outputBytes out).toOption, own with
        | some a, some b => a.data == b.data
        | _, _ => false
  return commutes

/-- Whether a statement-level conditional sits in an initializer the owner plan does not
model: a table's, a segment's (offsets and items) or a memory's data. -/
partial def condsInOtherInitializers (m : Module Loc) : Bool :=
  let has (i : Instr Loc) : Bool := !(Conditions.instrItems i).isEmpty
  m.any fun f => match f.desc with
    | .table _ _ _ _ (some i) _ => has i
    | .elem _ _ md is _ => is.any has || (match md with | .active _ o => has o | _ => false)
    | .data _ (.active _ o) _ _ => has o
    | .memory _ _ _ _ _ d _ => d.any (has ·.offset)
    | .conditional _ th el => condsInOtherInitializers th.desc ||
        ((el.map (condsInOtherInitializers ·.desc)).getD false)
    | _ => false

/-- Owner scopes from upstream's plan (`Conditions.plan`), where it is modelled: every
variable boolean, conditionals only at field level, in function bodies and in global
initializers (`condsInOtherInitializers`), and Phase A within upstream's 4096-run limit
(`none` otherwise; the heuristic path then applies). Where it is
modelled, the plan must be complete: every branch has an owner run. A branch without one
is reported, never lowered in another scope. -/
def ownerScopes? (m : Module Loc) (vars : Conditions.Vars) (configs : List Conditions.Config) :
    Except Error (Option Lower.OwnerScopes) := do
  let is := Conditions.items m
  if is.isEmpty || condsInOtherInitializers m || !(vars.all (·.2.kind == .bool)) then return none
  let p := Conditions.plan vars configs is
  if p.truncated then return none
  let unowned := (Conditions.branches is).filter fun (k, side) => (p.owner k side).isNone
  if let (k, side) :: _ := unowned then
    throw (.unsupported "module"
      s!"the owner plan leaves the {if side then "then" else "else"} branch at {k.start}-{k.stop} without an owner run; not lowered (module lane)")
  return some { primary := p.selection 0
                owner := fun k side => (p.owner k side).map p.selection
                ownerRun := p.owner
                runSelection := p.selection
                runs := p.runs
                forced := p.forced }

/-- The scopes of run `r`'s partial reference lowering (`Pipeline.Provenance`): every
side `r` selects is lowered by `r`, every other side is a hole, and the top level is
`r`'s. -/
def referenceScopes (os : Lower.OwnerScopes) (r : Nat) : Lower.OwnerScopes :=
  let sel := os.runSelection r
  { primary := sel
    owner := fun k side => if sel k == some side then some sel else none
    ownerRun := fun k side => if sel k == some side then some r else none
    runSelection := fun _ => sel
    runs := os.runs
    partialRef := true
    topRun := r
    forced := os.forced }

/-- The plan's owners in the canonical order of `Provenance.ownerSequence`, walked over the
plan's own items from the source (`Conditions.items`: field-level conditionals, and the
statement-level ones of each body, in source order), not over the lowering's output. -/
partial def planOwners (os : Lower.OwnerScopes) (is : List Conditions.Item) : List (Option Nat) :=
  is.flatMap fun
    | .cond k _ th el => os.ownerRun k true :: planOwners os th ++
        ((el.map fun e => os.ownerRun k false :: planOwners os e).getD [])
    | .body _ b => planOwners os b

/-- The plan's owner tree (`Provenance.OwnerTree`), walked over the plan's own items from
the source: the items outside any body are field-level conditionals, those inside a body
(`.body`) statement-level ones. -/
partial def planTree (os : Lower.OwnerScopes) (inBody : Bool) (is : List Conditions.Item) :
    List Provenance.OwnerTree :=
  is.map fun
    | .cond k _ th el =>
      let t := (os.ownerRun k true, planTree os inBody th)
      let e := el.map fun e => (os.ownerRun k false, planTree os inBody e)
      if inBody then .stmt t e else .field t e
    | .body _ b => .body (planTree os true b)

/-- The largest plan whose runs' references are lowered for the owner-run parity check;
beyond it the parity is not checked (the isolated guard decides). -/
def parityRunBound : Nat := 256

/-- Owner-run parity of the combined output `t` (provenance `prov`, `complete` when it
accounts for every field): `.error why` when it cannot be checked completely (provenance
incomplete, more runs than `parityRunBound`, or a reference that cannot be lowered or
whose own provenance is incomplete), else the check's result. The module's own metadata
(its name) is compared with the primary run's reference; its fields, features and
synthesized fields included, by `checkOwnerParity`. -/
def ownerParity (o : Options) (m : Module Loc) (os : Lower.OwnerScopes) (t : Text.Module)
    (prov : List Provenance.Piece) (complete : Bool) : Except String (Except String Unit) := do
  unless complete do throw "the provenance does not account for every emitted field"
  if os.runs > parityRunBound then throw s!"{os.runs} runs exceed the parity bound of {parityRunBound}"
  -- The labels are anchored to the plan: the owners the provenance records, in canonical
  -- order, must be the plan's, walked independently over its source items.
  unless Provenance.ownerSequence prov == planOwners os (Conditions.items m) do
    return .error "the provenance's owners differ from the plan's owners for the same conditionals"
  -- The vector alone does not fix the shape: a nested conditional moved out to a sibling,
  -- a then-nested one moved to an absent else, or a statement conditional recorded as a
  -- field-level one keeps it. The owner trees keep field and statement groups, nesting
  -- and absent elses. (A global initializer's conditionals, `.body 0`, never get here:
  -- owner-mode lowering refuses them before forming a provenance.)
  unless Provenance.ownerTree prov == planTree os false (Conditions.items m) do
    return .error "the provenance's conditionals differ in shape from the plan's (field and statement groups, nesting or else sides)"
  let mut refs : List (Nat × Provenance.Reference) := []
  let mut name0 : Option String := none
  for r in [0:os.runs] do
    let (tr, pr, ok) ← match Lower.lowerModuleProv m { moduleOptions o with owners := some (referenceScopes os r) } with
      | .ok x => pure x
      | .error e => throw s!"run {r}'s reference cannot be lowered ({e})"
    unless ok do throw s!"run {r}'s reference provenance does not account for every field"
    if r == 0 then name0 := tr.name
    refs := refs ++ [(r, (tr.fields, pr))]
  unless t.name == name0 do return .error "the module name differs from run 0's reference"
  -- Generated type declarations (`<func:f>`, `<string>`) belong to the module, not to a
  -- run: checked as a set against the union of the references'
  -- (`Provenance.checkGenerated`), the other fields piece by piece, as before.
  let (fs, ps, g) ← Provenance.splitGenerated t.fields prov
  let mut refs' : List (Nat × Provenance.Reference) := []
  let mut gs := []
  for (r, (rf, rp)) in refs do
    let (rf', rp', rg) ← Provenance.splitGenerated rf rp
    refs' := refs' ++ [(r, (rf', rp'))]
    gs := gs ++ [(r, rg)]
  let pieces := Provenance.checkOwnerParity (fun r => List.lookup r refs') fs ps
  -- Without generated declarations, nothing more is computed beyond the split above (a
  -- linear scan of the combined output and each reference for trailing generated fields).
  if g.isEmpty && gs.all (·.2.isEmpty) then return pieces
  -- With them, a numeric type index anywhere in a type definition or field value type
  -- fails closed: it could denote a generated slot, whose index differs between a
  -- reference and the union (production lowering names every type index).
  if Provenance.numericTypeUse t.fields || refs.any (Provenance.numericTypeUse ·.2.1) then
    throw "a numeric type index appears where generated type declarations are present"
  -- The names a definition may refer to: stable in the combined output, and declared
  -- identically at the top level of every run's reference.
  let stable := Provenance.stableNames t.fields
  unless Provenance.stableAcrossRuns stable t.fields (refs.map (·.2.1)) do
    throw "a top-level type is declared differently in a run's reference"
  match ← Provenance.checkGenerated stable g gs with
  | .error msg => return .error msg
  | .ok () => return pieces

/-- How an undecided invalid combined output is reported. Upstream may reject such a
module with a type error (its own stitched output invalid) before any refusal to emit
it, so in plain WAT and binary this stays unsupported rather than becoming the refusal. -/
def stitchedInvalid : String := "the combined output is invalid in a configuration"

/-- Whether `lowerConditional`'s error must be reported as such in plain WAT and binary,
before the refusal to emit open conditionals: a configuration's type error, which is
upstream's too, or an undecided invalid combined output. -/
def reportedBeforeRefusal : Error → Bool
  | .typing _ => true
  | .unsupported "module" msg => msg.startsWith stitchedInvalid
  | _ => false

/-- A module with open conditionals: every configuration type-checked on its own (the
only source of rejections), then the combined lowering, validated in every configuration
(an invalid one is unsupported, never a rejection). Then accepted:
* with the owner plan and complete owner-run provenance: when every piece matches its
  owner run's reference (`ownerParity`, `Pipeline.Provenance`); a mismatch is
  unsupported;
* otherwise (no plan, or parity not checkable): when the heuristic admits it (without the
  plan) and it commutes with every configuration's isolated lowering.
Every other outcome is unsupported, with the reason. -/
def lowerConditional (o : Options) (m : Module Loc) : Except Error Text.Module := do
  let (vars, lowered) ← checkConfigurations o m
  let configs := lowered.map (·.1)
  -- Every configuration is well typed, but the combined lowering elaborates all
  -- branches over the union of their declarations. Its failure proves nothing about
  -- where the fault is: the observed case is a branch contradictory guards make
  -- unreachable (`#[if(a)] { #[if(not(a))] { … } }`), but the union context could also
  -- lose a guard-dependent binding or type. So it is never a verdict here.
  let owners ← ownerScopes? m vars configs
  let mut parityUnchecked : Option String := none
  let (t, prov, complete) ← match Lower.lowerModuleProv m { moduleOptions o with owners } with
    | .ok r => pure r
    | .error msg => match classify msg with
      | .typing msg => throw (.unsupported "module"
          s!"combined conditional lowering failed after each configuration type-checked: {msg} (module lane)")
      | e => throw e
  -- Every rejection has come from a configuration typed on its own. The combined output
  -- is a different object: its failure in a configuration may come from a declaration
  -- selected otherwise than upstream's owner runs select it, so it is never decisive.
  -- The reasons differ with the plan: without it, branch selection itself is the
  -- heuristic's; with it, selection follows upstream's owner runs and function bodies are
  -- replayed per run with their own rolling globals (`Elab.Config.replay`), and what is
  -- missing is an acceptance test against owner runs rather than isolated lowerings.
  let undecidedReason := if owners.isSome
    then "with upstream's owner plan; only configurations typed on their own reject, so this is not decided"
    else "owner-run selection is not implemented, so this is not decided"
  let commutes ← match checkStitchedCommuting o m vars lowered t with
    | .error (.typing msg) => throw (.unsupported "module"
        s!"{stitchedInvalid} ({msg}) after each configuration type-checked on its own, {undecidedReason} (module lane)")
    | .error e => throw e
    | .ok b => pure b
  -- With the owner plan and complete provenance, acceptance is owner-run parity: every
  -- piece equals the same piece of its owner run's reference lowering
  -- (`Pipeline.Provenance`), in place of isolated-`-D` byte equality. A mismatch refuses
  -- the module even where isolated equality would hold. Where the parity cannot be
  -- checked completely, the isolated guard below decides, as before.
  if let some os := owners then
    match ownerParity o m os t prov complete with
    | .ok (.ok ()) => return t
    | .ok (.error msg) => throw (.unsupported "module"
        s!"the combined output, built with upstream's owner plan, does not match its owner runs: {msg} (module lane)")
    | .error why => parityUnchecked := some why
  -- A valid combined output is not a correctness claim either: the heuristic must admit
  -- it, and it must commute with every configuration's isolated lowering.
  -- With the owner plan, each branch was typed in its owner run's environment and the
  -- code outside in the primary run's, as upstream does; the heuristic is not needed.
  unless owners.isSome || heuristicAdmits m vars configs do
    throw (.unsupported "module"
      "a name is declared in several conditional branches, and the declaration each use selects may differ from upstream's owner runs; owner-run selection is not implemented (module lane)")
  unless commutes do
    throw (.unsupported "module" (if owners.isSome
      then s!"the combined output, built with upstream's owner plan, could not be checked against its owner runs ({parityUnchecked.getD "not checked"}), and differs in a configuration from that configuration's own lowering, so it is not accepted (module lane)"
      else "the combined output, resolved in a configuration, differs from that configuration's own lowering; owner-run selection is not implemented (module lane)"))
  return t

/-- **Wax bytes → WebAssembly binary.** -/
def compile (o : Options) (src : ByteArray) : Except Error ByteArray := do
  let m ← (frontEnd o src).mapError fun
    | .parse e => .parse e
    | .specialize s => .specialize s
  unless (openConds m).isEmpty do
    -- Upstream types and validates every configuration, then refuses to emit a module
    -- that still has conditionals (`Conditional_in_binary`): an error in a
    -- configuration comes first, and the refusal holds whatever the exploration covers.
    match lowerConditional o m with
    | .error e => if reportedBeforeRefusal e then throw e else
        throw (.resolve "Conditional annotations cannot be emitted to the WebAssembly binary format.")
    | .ok _ => throw (.resolve "Conditional annotations cannot be emitted to the WebAssembly binary format.")
  let out ← toOutput o m
  (Binary.outputBytes out).mapError .encode

/-- **Wax bytes → WAT** (`-f wat`). `plain` is reassemblable WAT (`--desugar`), which
refuses open conditionals; `wax` keeps the Wax WAT extensions, `(@if …)` included. -/
def compileWat (o : Options) (mode : Wat.Mode) (src : ByteArray) : Except Error String := do
  let m ← (frontEnd o src).mapError fun
    | .parse e => .parse e
    | .specialize s => .specialize s
  if (openConds m).isEmpty then return ← toWat o mode m
  if mode == .plain then
    -- As in binary, an error in a configuration comes before the refusal.
    match lowerConditional o m with
    | .error e => if reportedBeforeRefusal e then throw e else
        throw (.resolve "A conditional annotation cannot be desugared to plain WebAssembly text.")
    | .ok _ => throw (.resolve "A conditional annotation cannot be desugared to plain WebAssembly text.")
  let t ← lowerConditional o m
  (Wat.renderModule mode t).mapError .encode

/-- **Wax bytes → portable WAT** (`-f wat --desugar --portable`, opt-in). It lowers as
`compileWat o .plain` does, then applies the repairs of `Wat.Portable` before printing.
`compileWat` itself is unchanged.

Its verdicts are **not** those of `compileWat o .plain`: the repairs resolve the module
(F1), so this path also fails on a module that the resolver rejects, where
`compileWat o .plain` would print it. An open conditional is refused as by
`compileWat o .plain`.

Reassembly to the same binary under standard tools is the aim, not a guarantee: it has
been observed with the pinned `wasm-tools` on fixtures and the conformance corpus only
(see `Wat.Portable`, `Wat.TypeSection`). -/
def compileWatPortable (o : Options) (src : ByteArray) : Except Error String := do
  let m ← (frontEnd o src).mapError fun
    | .parse e => .parse e
    | .specialize s => .specialize s
  if !(openConds m).isEmpty then return ← compileWat o .plain src
  let t ← (Lower.lowerModule m (moduleOptions o)).mapError classify
  let t ← (Wat.Portable.prepare (resolveOptions o) t).mapError .resolve
  (Wat.Portable.print t).mapError .encode

/-- A decompiler's module: erase the width expectations, then compile. -/
def compileDecomp (o : Options) (m : Module DecompInfo) : Except Error ByteArray := do
  let out ← toOutput o (m.mapInfo DecompInfo.erase)
  (Binary.outputBytes out).mapError .encode

end Silmaril.Wasm.Wax.Full.Pipeline
