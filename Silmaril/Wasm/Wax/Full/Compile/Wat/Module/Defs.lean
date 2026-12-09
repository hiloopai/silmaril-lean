module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Render.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Aliases.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Sugar.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.DeclareRefs.Defs

@[expose] public section

/-! # Wax full lowering: WAT rendering of a text module

`modulefield` and `prepare` of `src/lib-wasm/output.ml` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). This prints the published text module
(`Target.Text.Module`).

There are two output modes:
* `Mode.wax` prints what upstream prints, Wax extensions included: `(@type $a)` uses and
  definitions, `(@feature …)`, `(@string …)` and `(@if …)`.
* `Mode.plain` prints the module without Wax-only syntax, as `wax --desugar` does:
  - aliases are expanded (`Aliases.expand`);
  - functions referenced only from bodies are declared (`Resolve.declareRefs`), which
    strict reference validation requires;
  - `(@feature …)` is dropped; it changes only the `target_features` custom section;
  - `(@string …)`/`(@char …)` instructions are checked and replaced by their expansion
    (`SugarExpand.expandChecked`) before anything else; a `(@string $g …)` global field
    and `(@if …)` are errors.

  This is not, in general, WebAssembly 3.0 Core WAT. It uses the text syntax of every
  post-3.0 proposal the module uses, and of compact imports. It keeps the
  `(@metadata.code.…)` annotations, which a Core 3.0 reader treats as whitespace and a
  hint-aware reader turns into custom sections. `Wat.Plain.plainProfile` computes those
  requirements for each module.

Both modes print type uses as written: an explicit `(type $t)` stays, and an inline
signature stays inline. Hints stay on their instructions.

The layout follows upstream's structure:
* one field per line;
* a function, global or table initializer opens on its own line, with one instruction
  per line, indented, and the closing parenthesis on its own line;
* an unnamed module has no `(module …)` wrapper.

Upstream may break a long field over several lines and pack short ones; this layout does
not. The tests compare fields token by token with upstream (see `golden.py`) and
instruction lines exactly.

Offsets are written folded when they are a single instruction (`(i32.const 0)`), as
upstream prints them after `--unfold`, and as `(offset …)` otherwise. Element items are
written `(item …)` with flat instructions, or as a plain index list when the segment is
`func` (non-null function references) and every item is a `ref.func`. Type definitions
and recursion groups wider than upstream's margin are broken as upstream breaks them.
-/

namespace Silmaril.Wasm.Wax.Full.Wat

open Target Target.Text Silmaril.Wasm.Wax.Full.Escape

inductive Mode where
  | wax | plain
  deriving Repr, DecidableEq, Inhabited

def exportToks (ex : List String) : List String :=
  ex.map fun e => paren ["export", quote e]

/-- `fundecl`: a type use, with an empty inline signature omitted. -/
def funDecl (t : TTypeUse) : List String :=
  (t.1.map fun i => [paren ["type", idx i]]).getD [] ++
  (t.2.map fun f => if f.params.isEmpty && f.results.isEmpty then [] else funcType f).getD []

def tableType (t : Target.Text.TableType) : List String := limits t.limits ++ [refType t.reftype]

def kindName : ExternKind → String
  | .func => "func" | .table => "table" | .memory => "memory" | .global => "global"
  | .tag => "tag"

/-- The kind keyword and description of an import. -/
def importParts : Target.Text.ImportDesc → String × List String
  | .func exact tu => ("func", if exact then [paren ("exact" :: funDecl tu)] else funDecl tu)
  | .global g => ("global", [globalType g])
  | .tag tu => ("tag", funDecl tu)
  | .memory l => ("memory", limits l)
  | .table t => ("table", tableType t)

def importDescTok (id : Option String) (d : Target.Text.ImportDesc) : String :=
  let (k, ts) := importParts d
  paren (k :: optId id ++ ts)

/-- The instruction tokens of an inline expression (`(item …)`, `(offset …)`). -/
def inline (e : List TInstr) : Except String (List String) := do
  let ls ← instrsLines 0 e
  pure (ls.map (·.text))

/-- `expr name e`: a single instruction folded, several under `(name …)`. -/
def exprTok (name : String) (e : List TInstr) : Except String String := do
  match e with
  | [i] =>
    match i with
    | .block .. | .loop .. | .if .. | .tryTable .. | .try .. | .hinted .. =>
      pure (paren (name :: (← inline e)))
    | _ => pure (paren [← plain i])
  | _ => pure (paren (name :: (← inline e)))

/-- `function_indices`: the targets, when every item is one `ref.func`. -/
def functionIndices (es : List (List TInstr)) : Option (List TIdx) :=
  es.mapM fun | [.refFunc f] => some f | _ => none

def dataElem : DataValElem → String
  | .str b => quoteBytes b
  | .numList t vs => paren (storageType t :: vs)
  | .v128List vs => paren ("v128" :: vs.flatMap fun v => shape v.shape :: v.lanes)

/-- A field's lines (rendered at depth 0) as a compact `Doc`: a one-line field is an atom;
a field opened on several lines (`(head`, items, `)`) is a list of those items. -/
def linesDoc : List Line → Doc
  | [l] => .atom l.text
  | l :: rest => .list (l.text.drop 1).toString ((rest.dropLast).map (Doc.atom ·.text))
  | [] => .atom ""

/-- A function's head `(func $f (export …)… (type $t)?` and its signature block: on
one line when they fit, otherwise the signature on the next line one level in, filled
(upstream's `fundecl` block inside the head box). -/
def funcHeadLines (d : Nat) (head sig : List String) : List Line :=
  let first := "(" ++ " ".intercalate head
  if sig.isEmpty then [⟨d, first⟩]
  else
    let one := first ++ " " ++ " ".intercalate sig
    if 2 * d + one.length ≤ margin then [⟨d, one⟩]
    else ⟨d, first⟩ :: fillLines (d + 1) sig

/-- The signature block of a type use: its parameters and results (`fundecl`). -/
def sigItems (t : TTypeUse) : List String :=
  (t.2.map fun f => if f.params.isEmpty && f.results.isEmpty then [] else funcType f).getD []

/-- A field opened on its own line, with indented instruction lines and the closing
parenthesis alone. -/
def opened (d : Nat) (head : List String) (pre : List String) (body : List TInstr) :
    Except String (List Line) := do
  pure ([⟨d, "(" ++ " ".intercalate head⟩] ++ pre.map (⟨d + 1, ·⟩) ++
    (← instrsLines (d + 1) body) ++ [⟨d, ")"⟩])

def addrType (a : AddressType) : List String := match a with | .i32 => [] | .i64 => ["i64"]

/-- A type definition as upstream's list: `(type $x` then the composite type (or the
`(sub …)` list holding it), laid out compactly. -/
def subTypeDoc (name : Option String) (s : Target.SubType TIdx String) : Doc :=
  let clauses :=
    (s.describes.map fun i => [paren ["describes", idx i]]).getD [] ++
    (s.descriptor.map fun i => [paren ["descriptor", idx i]]).getD []
  let head := " ".intercalate ("type" :: optId name)
  if s.final && s.supertype.isNone then
    .list head ((clauses ++ [compType s.typ]).map .atom)
  else
    let sub := "sub" :: (if s.final then ["final"] else []) ++
      (s.supertype.map fun i => [idx i]).getD []
    .list head [.list (" ".intercalate (sub ++ clauses)) [.atom (compType s.typ)]]

/-- A recursion group at depth `d`: a single member is printed alone; otherwise
`(rec` with one member per line when it does not fit, as upstream lays it out. -/
def recLines (d : Nat) (r : Target.RecType TIdx String) : List Line :=
  match r.toList with
  | [(n, s)] => (subTypeDoc n s).topLines d
  | l => (Doc.list "rec" (l.map fun (n, s) => subTypeDoc n s)).topLines d

/-- A field `(head… item…)` on one line if it fits within the margin; otherwise, as
upstream's broken list, the head on its own line, one item per line one level in, and the
closing parenthesis alone. -/
def listLines (d : Nat) (head items : List String) : List Line :=
  let one := paren (head ++ items)
  if 2 * d + one.length ≤ margin then [⟨d, one⟩]
  else [⟨d, "(" ++ " ".intercalate head⟩] ++ items.map (⟨d + 1, ·⟩) ++ [⟨d, ")"⟩]

/-- Whether a field holds instructions that upstream lays out one per line
(`Vertical_block` in `output.ml`), directly or inside a nested conditional. -/
def fieldVertical : ModuleField → Bool
  | .func _ _ _ body _ _ => !body.isEmpty
  | .global _ _ init _ => !init.isEmpty
  | .table _ _ (.expr e) _ => !e.isEmpty
  | .moduleIf _ th el => fieldsVertical th || (match el with | some fs => fieldsVertical fs | none => false)
  | _ => false
where
  fieldsVertical : List ModuleField → Bool
    | [] => false
    | f :: fs => fieldVertical f || fieldsVertical fs

/-- The lines of one module field at depth `d`. -/
def fieldLines (mode : Mode) (d : Nat) : ModuleField → Except String (List Line)
  | .types r => pure (recLines d r)
  | .import_ m n id desc [] =>
    pure ((Doc.list (" ".intercalate ["import", quote m, quote n])
      [.atom (importDescTok id desc)]).topLines d)
  | .import_ m n id desc ex =>
    let (k, ts) := importParts desc
    -- `(kind $id (export …) (import …)` then the description, as upstream's list.
    let items := match desc with
      | .func false tu | .tag tu =>
        (tu.1.map fun i => [paren ["type", idx i]]).getD [] ++
          (match sigItems tu with | [] => [] | sig => [" ".intercalate sig])
      | _ => ts
    pure ((Doc.list (" ".intercalate (k :: optId id ++ exportToks ex ++
      [paren ["import", quote m, quote n]])) (items.map .atom)).topLines d)
  | .importGroup1 m items =>
    pure (listLines d ["import", quote m] (items.map fun (n, id, desc) =>
      paren ["item", quote n, importDescTok id desc]))
  | .importGroup2 m desc items =>
    pure (listLines d ["import", quote m] (items.map (fun n => paren ["item", quote n]) ++
      [importDescTok none desc]))
  | .func id tu locals body ex prio => do
    let head := "func" :: optId id ++ exportToks ex ++
      (tu.1.map fun i => [paren ["type", idx i]]).getD []
    let sig := sigItems tu
    let prioLines := (prio.map fun p => [(⟨d + 1, priorityHint p⟩ : Line)]).getD []
    -- Locals pack into lines one level in (upstream's `hov` box).
    let localLines :=
      fillLines (d + 1) (locals.map fun (n, t) => paren ("local" :: optId n ++ [valType t]))
    let flat := paren (head ++ sig ++ (prio.map fun p => [priorityHint p]).getD [] ++
      locals.map fun (n, t) => paren ("local" :: optId n ++ [valType t]))
    if body.isEmpty && 2 * d + flat.length ≤ margin then pure [⟨d, flat⟩]
    else
      pure (funcHeadLines d head sig ++ prioLines ++ localLines ++
        (← instrsLines (d + 1) body) ++ [⟨d, ")"⟩])
  | .memory id l none ex => pure [⟨d, paren ("memory" :: optId id ++ exportToks ex ++ limits l)⟩]
  | .memory id l (some init) ex =>
    pure [⟨d, paren ("memory" :: optId id ++ exportToks ex ++ addrType l.addressType ++
      [paren ("data" :: init.map dataElem)])⟩]
  | .table id t .default ex =>
    pure [⟨d, paren ("table" :: optId id ++ exportToks ex ++ tableType t)⟩]
  | .table id t (.expr e) ex => opened d ("table" :: optId id ++ exportToks ex ++ tableType t) [] e
  | .table id t (.segment es) ex => do
    let items ← match functionIndices es with
      | some fs => pure (fs.map idx)
      | none => es.mapM fun e => do pure (paren ("item" :: (← inline e)))
    pure [⟨d, paren ("table" :: optId id ++ exportToks ex ++ addrType t.limits.addressType ++
      [refType t.reftype, paren ("elem" :: items)])⟩]
  | .tag id tu ex => pure [⟨d, paren ("tag" :: optId id ++ exportToks ex ++ funDecl tu)⟩]
  | .global id g init ex => opened d ("global" :: optId id ++ exportToks ex ++ [globalType g]) [] init
  | .export n k i => pure [⟨d, paren ["export", quote n, paren [kindName k, idx i]]⟩]
  | .start f => pure [⟨d, paren ["start", idx f]⟩]
  | .elem id t init m => do
    let lst := if t.nullable = false && t.typ = .func then functionIndices init else none
    let modeToks ← match m with
      | .passive => pure []
      | .declare => pure ["declare"]
      | .active i off => do
        pure ((if i = .num 0 then [] else [paren ["table", idx i]]) ++ [← exprTok "offset" off])
    let items ← match lst with
      | some fs => pure (fs.map idx)
      | none => init.mapM fun e => do pure (paren ("item" :: (← inline e)))
    -- Upstream prints the items as a second block after the head block, so an empty
    -- segment keeps the separating space: `(elem $e funcref )`.
    let head := "elem" :: optId id ++ modeToks ++ [if lst.isSome then "func" else refType t]
    let text := paren (head ++ items)
    if items.isEmpty then pure [⟨d, (text.dropEnd 1).toString ++ " )"⟩]
    else if 2 * d + text.length ≤ margin then pure [⟨d, text⟩]
    -- Too long: the head block, then the items block filled one level in, and the
    -- closing parenthesis alone.
    else pure (⟨d, "(" ++ " ".intercalate head⟩ :: fillLines (d + 1) items ++ [⟨d, ")"⟩])
  | .data id init m => do
    let modeToks ← match m with
      | .passive => pure []
      | .active i off => do
        pure ((if i = .num 0 then [] else [paren ["memory", idx i]]) ++ [← exprTok "offset" off])
    pure [⟨d, paren ("data" :: optId id ++ modeToks ++ init.map dataElem)⟩]
  | .stringGlobal id ty init =>
    if mode = .plain then throw "(@string …) has no plain WAT form; desugar it first"
    else pure [⟨d, paren ("@string" :: idSpelling id :: (ty.map fun i => [idx i]).getD [] ++
      init.map quote)⟩]
  | .featureAnnotation n => pure (if mode = .plain then [] else [⟨d, featureAnnotation n⟩])
  | .typeAlias a t => pure (if mode = .plain then [] else [⟨d, typeAliasDef a t⟩])
  | .moduleIf c th el =>
    if mode = .plain then throw "(@if …) has no plain WAT form; specialize it first"
    else do
      let thenDoc := Doc.list "@then" (← fieldDocs mode th)
      let elseDocs ← match el with
        | none => pure []
        | some fs => do pure [Doc.list "@else" (← fieldDocs mode fs)]
      let doc := Doc.list ("@if " ++ cond c) (thenDoc :: elseDocs)
      -- upstream's `needs_vertical_layout`: a field whose instructions print one per line
      -- (a function body, a global or table initializer) forces the top-level conditional
      -- to break, however short.
      if (th ++ el.getD []).any fieldVertical then
        match doc with
        | .list h is => pure (⟨d, "(" ++ h⟩ :: Doc.linesList (d + 1) is ++ [⟨d, ")"⟩])
        | .atom a => pure [⟨d, a⟩]
      else pure (doc.topLines d)
where
  fieldDocs (mode : Mode) : List ModuleField → Except String (List Doc)
    | [] => pure []
    | f :: fs => do pure (linesDoc (← fieldLines mode 0 f) :: (← fieldDocs mode fs))

/-- Whether a field's instructions contain an unresolved instruction-level `(@if …)`. -/
def hasIfAnnotation (f : ModuleField) : Bool :=
  let any (is : List TInstr) : Bool :=
    (preorderList is).any fun | .ifAnnotation .. => true | _ => false
  match f with
  | .func _ _ _ body _ _ => any body
  | .global _ _ init _ => any init
  | .table _ _ (.expr e) _ => any e
  | .table _ _ (.segment es) _ => es.any any
  | .elem _ _ init m => init.any any || (match m with | .active _ off => any off | _ => false)
  | .data _ _ (.active _ off) => any off
  | _ => false

/-- `prepare`: a module in the given mode, each line ended by a newline. -/
def renderModule (mode : Mode) (m : Target.Text.Module) : Except String String := do
  if mode = .plain && m.fields.any hasIfAnnotation then
    throw "(@if …) has no plain WAT form; specialize it first"
  let m ← if mode = .plain then do Aliases.expand (Resolve.declareRefs (← SugarExpand.expandChecked m))
    else do SugarExpand.check m; pure m
  let ls ← match m.name with
    | none => (m.fields.mapM (fieldLines mode 0)).map List.flatten
    | some n => do
      let inner ← m.fields.mapM (fieldLines mode 1)
      let flat := "(module " ++ idSpelling n ++
        String.join (inner.flatten.map (" " ++ ·.text)) ++ ")"
      -- Without fields that print instructions one per line, a named module that fits is
      -- one line, as upstream's list; otherwise one field per line.
      if !(m.fields.any fieldVertical) && inner.all (·.length == 1) && flat.length ≤ margin then
        pure [⟨0, flat⟩]
      else pure ([⟨0, "(module " ++ idSpelling n⟩] ++ inner.flatten ++ [⟨0, ")"⟩])
  pure (String.join (ls.map fun l => l.render ++ "\n"))

end Silmaril.Wasm.Wax.Full.Wat
