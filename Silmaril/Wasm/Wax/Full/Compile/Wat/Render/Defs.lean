module

public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Mnemonic.Defs

@[expose] public section

/-! # Wax full lowering: WAT renderer for the text instance

The WAT printer of `src/lib-wasm/output.ml` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), for the types and the flat
(unfolded) instruction sequences of `Target.Instr Spelling.text`.

What is reproduced:
* every type and instruction spelling, including the abbreviations upstream applies:
  `funcref`-style short reference types, grouped unnamed `(param …)`, omitted memory and
  table index `0`, omitted `offset=0` and natural `align=`, the `(type x)` / inline
  signature parts of a type use;
* the `(@metadata.code.branch_hint …)`, `(@metadata.code.instr_freq …)` and
  `(@metadata.code.call_targets …)` annotations of hinted instructions, and
  `(@metadata.code.compilation_priority …)` for a function;
* `(@type $a)` value-type alias uses;
* the flat layout of `wax --unfold`: one instruction per line, block bodies indented by
  two spaces, `else`/`catch`/`catch_all`/`end` at the block's indentation, `try_table`
  clauses one per line in the body, annotations of an `if` (or any block instruction)
  on their own lines and those of other instructions before it on the same line.

What is not:
* the folded layout (`(i32.add (local.get 0) …)`), which upstream builds from a
  `Folded` node (`folding.ml`) that the shared syntax does not have;
* line breaking inside a parenthesised group or an annotation wider than the margin;
  `fill` reproduces upstream's wrapping between an instruction's top-level items.
* module fields, which belong to the module shape (track T2).

Rendering fails, rather than printing an unreadable or invalid token, for operators
without an opcode (`Wat.Mnemonic`), a `v128` literal with the wrong number of
components, and a call-target percentage beyond six significant digits (upstream
prints it with `%g`, which would round it).
-/

namespace Silmaril.Wasm.Wax.Full.Wat

open Target Silmaril.Wasm.Wax.Full.Escape

/-- `index`: a numeric index in decimal, a symbolic one as its `$id` spelling. -/
def idx : TIdx → String
  | .num n => toString n
  | .id s => idSpelling s

/-- `opt_id`: an optional label or binding name. -/
def optId : Option String → List String
  | none => []
  | some s => [idSpelling s]

/-- A parenthesised list of tokens. -/
def paren (ts : List String) : String := "(" ++ " ".intercalate ts ++ ")"

/-! ## Types -/

def heapType : Target.HeapType TIdx → String
  | .type i => idx i
  | .exact i => paren ["exact", idx i]
  | h => (h.keyword).getD ""

def refType (r : Target.RefType TIdx) : String :=
  if r.nullable then
    match r.typ with
    | .func => "funcref" | .noFunc => "nullfuncref"
    | .extern => "externref" | .noExtern => "nullexternref"
    | .any => "anyref" | .eq => "eqref" | .i31 => "i31ref"
    | .struct => "structref" | .array => "arrayref" | .none => "nullref"
    | .exn => "exnref" | .noExn => "nullexnref"
    | .cont => "contref" | .noCont => "nullcontref"
    | h => paren ["ref", "null", heapType h]
  else paren ["ref", heapType r.typ]

def valType : TValType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64" | .v128 => "v128"
  | .ref r => refType r
  | .alias a => paren ["@type", idSpelling a]

def packedType : PackedType → String | .i8 => "i8" | .i16 => "i16"

def storageType : StorageType TIdx String → String
  | .value t => valType t
  | .packed p => packedType p

def fieldType (f : FieldType TIdx String) : String :=
  if f.mutable then paren ["mut", storageType f.typ] else storageType f.typ

def globalType (g : Target.GlobalType TIdx String) : String :=
  if g.mutable then paren ["mut", valType g.typ] else valType g.typ

/-- `make_list`: `(kw t…)`, omitted when empty. -/
def kwList (kw : String) (ts : List String) : List String :=
  if ts.isEmpty then [] else [paren (kw :: ts)]

/-- `functype`: unnamed parameters grouped in one `(param …)`, otherwise one
`(param $x t)` per parameter; then `(result …)`. -/
def funcType (f : TFuncType) : List String :=
  let ps := f.params.toList
  let params :=
    if ps.all (·.1.isNone) then kwList "param" (ps.map (valType ·.2))
    else ps.map fun (n, t) => paren ("param" :: optId n ++ [valType t])
  params ++ kwList "result" (f.results.toList.map valType)

def compType : CompType TIdx String → String
  | .func f => paren ("func" :: funcType f)
  | .struct fs =>
    paren ("struct" :: fs.toList.map fun (n, f) => paren ("field" :: optId n ++ [fieldType f]))
  | .array f => paren ["array", fieldType f]
  | .cont i => paren ["cont", idx i]

/-- `subtype`: a type definition, with its optional name. -/
def subType (name : Option String) (s : Target.SubType TIdx String) : String :=
  let clauses :=
    (s.describes.map fun i => [paren ["describes", idx i]]).getD [] ++
    (s.descriptor.map fun i => [paren ["descriptor", idx i]]).getD []
  if s.final && s.supertype.isNone then
    paren ("type" :: optId name ++ clauses ++ [compType s.typ])
  else
    let sub := "sub" :: (if s.final then ["final"] else []) ++
      (s.supertype.map fun i => [idx i]).getD []
    paren ("type" :: optId name ++ [paren (sub ++ clauses ++ [compType s.typ])])

/-- A recursion group: a single member is printed alone, as upstream does. -/
def recType (r : Target.RecType TIdx String) : String :=
  match r.toList with
  | [(n, s)] => subType n s
  | l => paren ("rec" :: l.map fun (n, s) => subType n s)

/-- `typeuse'`: `(type x)` then the inline signature. -/
def typeUse (t : TTypeUse) : List String :=
  (t.1.map fun i => [paren ["type", idx i]]).getD [] ++ (t.2.map funcType).getD []

/-- `blocktype`. -/
def blockType : Option (Target.BlockType Spelling.text) → List String
  | none => []
  | some (.valType t) => [paren ["result", valType t]]
  | some (.typeUse t) => typeUse t

def limits (l : Limits) : List String :=
  (match l.addressType with | .i32 => [] | .i64 => ["i64"]) ++
  [toString l.min] ++ (l.max.map fun m => [toString m]).getD [] ++
  (if l.shared then ["shared"] else []) ++
  (l.pageSizeLog2.map fun p => [paren ["pagesize", toString (2 ^ p)]]).getD []

/-! ## Module-level directives

The spellings of the two module fields that are WAT annotations rather than sections:
`Feature_annotation` (the Wax `#![feature = "…"]` attribute) and `Type_alias`. Where
they go in a module is the module shape's business (track T2). -/

/-- `(@feature "name")`: the module declares it uses an optional proposal. -/
def featureAnnotation (name : String) : String := paren ["@feature", quote name]

/-- `(@type $id t)`: a value-type alias definition. -/
def typeAliasDef (name : String) (t : TValType) : String :=
  paren ["@type", idSpelling name, valType t]

/-! ## Hints (branch hinting and compilation hints) -/

/-- `Hints.never_opt` and `Hints.always_opt`. -/
def neverOpt : Nat := 0
def alwaysOpt : Nat := 127
def runOnce : Nat := 127

def hintAnnot (name : String) (payload : List String) : String :=
  paren (("@metadata.code." ++ name) :: payload)

def branchHint (likely : Bool) : String :=
  hintAnnot "branch_hint" [quoteBytes ⟨#[if likely then 1 else 0]⟩]

/-- `instr_freq_annotation`: the reserved values by keyword, a byte standing for a
whole executions-per-call ratio `2^(b-32) ≥ 1` as `(freq n)`, any other byte raw. -/
def freqHint (b : Nat) : String :=
  hintAnnot "instr_freq" <|
    if b = neverOpt then [paren ["never_opt"]]
    else if b = alwaysOpt then [paren ["always_opt"]]
    else if 32 ≤ b ∧ b ≤ 64 then [paren ["freq", toString (2 ^ (b - 32))]]
    else [quoteBytes ⟨#[b.toUInt8]⟩]

/-- `%g` of `pct / 100` for a percentage of at most six digits: the exact decimal,
without trailing zeros. -/
def percent (pct : Nat) : Except String String :=
  if pct ≥ 1000000 then throw s!"call-target percentage {pct} has more than six digits"
  else
    let whole := toString (pct / 100)
    let frac := pct % 100
    if frac = 0 then pure whole
    else if frac % 10 = 0 then pure (whole ++ "." ++ toString (frac / 10))
    else pure (whole ++ "." ++ (if frac < 10 then "0" else "") ++ toString frac)

def callTargetsHint (ts : List (TIdx × Nat)) : Except String String := do
  let items ← ts.mapM fun (f, pct) => do pure (paren ["target", idx f, ← percent pct])
  pure (hintAnnot "call_targets" items)

/-- `hint_annotations`, in section order. -/
def hintAnnotations (h : Hints TIdx) : Except String (List String) := do
  let b := (h.branch.map fun l => [branchHint l]).getD []
  let f := (h.freq.map fun x => [freqHint x]).getD []
  let t ← match h.targets with
    | none => pure []
    | some ts => do pure [← callTargetsHint ts]
  pure (b ++ f ++ t)

/-- `compilation_priority_annotations`, printed in a function after its type use. -/
def priorityHint (p : Priority) : String :=
  hintAnnot "compilation_priority" <|
    paren ["priority", toString p.compilation] ::
    (p.optimization.map fun o =>
      [if o = runOnce then paren ["run_once"] else paren ["optimization", toString o]]).getD []

/-! ## Instructions -/

/-- `memidx`: a memory or table index, omitted when it is the literal `0`. -/
def memIdx (i : TIdx) : List String := if i = .num 0 then [] else [idx i]

/-- `memarg`: `offset=` unless 0, `align=` unless natural. -/
def memArg (natural : Nat) (m : MemArg) : List String :=
  (if m.offset = 0 then [] else ["offset=" ++ toString m.offset]) ++
  (if m.align = natural then [] else ["align=" ++ toString m.align])

def need (o : Option String) (what : String) : Except String String :=
  match o with
  | some s => pure s
  | none => throw s!"no such instruction: {what}"

def laneCount : VecShape → Nat
  | .i8x16 => 16 | .i16x8 => 8 | .i32x4 => 4 | .i64x2 => 2 | .f32x4 => 4 | .f64x2 => 2

/-- `vec_const`: the shape keyword and one literal per lane. -/
def v128Lit (v : TV128) : Except String (List String) :=
  if v.lanes.length = laneCount v.shape then pure (shape v.shape :: v.lanes)
  else throw s!"v128 literal of shape {shape v.shape} has {v.lanes.length} components"

def const : TConst → String
  | .i32 l => "i32.const " ++ l | .i64 l => "i64.const " ++ l
  | .f32 l => "f32.const " ++ l | .f64 l => "f64.const " ++ l

def catchClause : Catch Spelling.text → String
  | .catch t l => paren ["catch", idx t, idx l]
  | .catchRef t l => paren ["catch_ref", idx t, idx l]
  | .catchAll l => paren ["catch_all", idx l]
  | .catchAllRef l => paren ["catch_all_ref", idx l]

def onClause : OnClause Spelling.text → String
  | .onLabel t l => paren ["on", idx t, idx l]
  | .onSwitch t => paren ["on", idx t, "switch"]

/-- The tokens of an instruction that is not a block, joined by spaces. -/
def plain : TInstr → Except String String
  | .unreachable => pure "unreachable" | .nop => pure "nop"
  | .throw t => pure ("throw " ++ idx t) | .throwRef => pure "throw_ref"
  | .contNew t => pure ("cont.new " ++ idx t)
  | .contBind a b => pure (" ".intercalate ["cont.bind", idx a, idx b])
  | .suspend t => pure ("suspend " ++ idx t)
  | .resume t on => pure (" ".intercalate ("resume" :: idx t :: on.map onClause))
  | .resumeThrow t g on =>
    pure (" ".intercalate ("resume_throw" :: idx t :: idx g :: on.map onClause))
  | .resumeThrowRef t on => pure (" ".intercalate ("resume_throw_ref" :: idx t :: on.map onClause))
  | .switch t g => pure (" ".intercalate ["switch", idx t, idx g])
  | .br l => pure ("br " ++ idx l) | .brIf l => pure ("br_if " ++ idx l)
  | .brTable ls d => pure (" ".intercalate ("br_table" :: (ls ++ [d]).map idx))
  | .brOnNull l => pure ("br_on_null " ++ idx l)
  | .brOnNonNull l => pure ("br_on_non_null " ++ idx l)
  | .brOnCast l a b => pure (" ".intercalate ["br_on_cast", idx l, refType a, refType b])
  | .brOnCastFail l a b =>
    pure (" ".intercalate ["br_on_cast_fail", idx l, refType a, refType b])
  | .brOnCastDescEq l a b =>
    pure (" ".intercalate ["br_on_cast_desc_eq", idx l, refType a, refType b])
  | .brOnCastDescEqFail l a b =>
    pure (" ".intercalate ["br_on_cast_desc_eq_fail", idx l, refType a, refType b])
  | .return => pure "return"
  | .call f => pure ("call " ++ idx f)
  | .callRef t => pure ("call_ref " ++ idx t)
  | .callIndirect tb t => pure (" ".intercalate ("call_indirect" :: memIdx tb ++ typeUse t))
  | .returnCall f => pure ("return_call " ++ idx f)
  | .returnCallRef t => pure ("return_call_ref " ++ idx t)
  | .returnCallIndirect tb t =>
    pure (" ".intercalate ("return_call_indirect" :: memIdx tb ++ typeUse t))
  | .drop => pure "drop"
  | .select none => pure "select"
  | .select (some ts) => pure (" ".intercalate ("select" :: kwList "result" (ts.map valType)))
  | .localGet x => pure ("local.get " ++ idx x)
  | .localSet x => pure ("local.set " ++ idx x)
  | .localTee x => pure ("local.tee " ++ idx x)
  | .globalGet x => pure ("global.get " ++ idx x)
  | .globalSet x => pure ("global.set " ++ idx x)
  | .load mem m t => pure (" ".intercalate (load t :: memIdx mem ++ memArg (numTypeAlign t) m))
  | .loadS mem m t w s => do
    pure (" ".intercalate ((← need (loadS t w s) "narrow load") :: memIdx mem ++
      memArg (narrowAlign w) m))
  | .store mem m t => pure (" ".intercalate (store t :: memIdx mem ++ memArg (numTypeAlign t) m))
  | .storeS mem m t w => do
    pure (" ".intercalate ((← need (storeS t w) "narrow store") :: memIdx mem ++
      memArg (narrowAlign w) m))
  | .atomic mem op m => do
    pure (" ".intercalate ((← need (atomic op) "atomic operation") :: memIdx mem ++
      memArg (atomicAlign op) m))
  | .atomicFence => pure "atomic.fence"
  | .memorySize m => pure (" ".intercalate ("memory.size" :: memIdx m))
  | .memoryGrow m => pure (" ".intercalate ("memory.grow" :: memIdx m))
  | .memoryFill m => pure (" ".intercalate ("memory.fill" :: memIdx m))
  | .memoryCopy a b =>
    pure (" ".intercalate ("memory.copy" ::
      (if a = .num 0 && b = .num 0 then [] else [idx a, idx b])))
  | .memoryInit m d => pure (" ".intercalate ("memory.init" :: memIdx m ++ [idx d]))
  | .dataDrop d => pure ("data.drop " ++ idx d)
  | .tableGet t => pure (" ".intercalate ("table.get" :: memIdx t))
  | .tableSet t => pure (" ".intercalate ("table.set" :: memIdx t))
  | .tableSize t => pure (" ".intercalate ("table.size" :: memIdx t))
  | .tableGrow t => pure (" ".intercalate ("table.grow" :: memIdx t))
  | .tableFill t => pure (" ".intercalate ("table.fill" :: memIdx t))
  | .tableCopy a b =>
    pure (" ".intercalate ("table.copy" ::
      (if a = .num 0 && b = .num 0 then [] else [idx a, idx b])))
  | .tableInit t e => pure (" ".intercalate ("table.init" :: memIdx t ++ [idx e]))
  | .elemDrop e => pure ("elem.drop " ++ idx e)
  | .refNull h => pure ("ref.null " ++ heapType h)
  | .refFunc f => pure ("ref.func " ++ idx f)
  | .refIsNull => pure "ref.is_null" | .refAsNonNull => pure "ref.as_non_null"
  | .refEq => pure "ref.eq"
  | .refTest r => pure ("ref.test " ++ refType r)
  | .refCast r => pure ("ref.cast " ++ refType r)
  | .refCastDescEq r => pure ("ref.cast_desc_eq " ++ refType r)
  | .refGetDesc t => pure ("ref.get_desc " ++ idx t)
  | .structNew t => pure ("struct.new " ++ idx t)
  | .structNewDefault t => pure ("struct.new_default " ++ idx t)
  | .structNewDesc t => pure ("struct.new_desc " ++ idx t)
  | .structNewDefaultDesc t => pure ("struct.new_default_desc " ++ idx t)
  | .structGet s t f => pure (" ".intercalate [optSignage "struct.get" s, idx t, idx f])
  | .structSet t f => pure (" ".intercalate ["struct.set", idx t, idx f])
  | .arrayNew t => pure ("array.new " ++ idx t)
  | .arrayNewDefault t => pure ("array.new_default " ++ idx t)
  | .arrayNewFixed t n => pure (" ".intercalate ["array.new_fixed", idx t, toString n])
  | .arrayNewData t d => pure (" ".intercalate ["array.new_data", idx t, idx d])
  | .arrayNewElem t e => pure (" ".intercalate ["array.new_elem", idx t, idx e])
  | .arrayGet s t => pure (optSignage "array.get" s ++ " " ++ idx t)
  | .arraySet t => pure ("array.set " ++ idx t)
  | .arrayLen => pure "array.len"
  | .arrayFill t => pure ("array.fill " ++ idx t)
  | .arrayCopy a b => pure (" ".intercalate ["array.copy", idx a, idx b])
  | .arrayInitData t d => pure (" ".intercalate ["array.init_data", idx t, idx d])
  | .arrayInitElem t e => pure (" ".intercalate ["array.init_elem", idx t, idx e])
  | .refI31 => pure "ref.i31"
  | .i31Get s => pure (signage "i31.get" s)
  | .const c => pure (const c)
  | .binOp op => pure (binOp op)
  | .unOp op => need (unOp op) "scalar unary operator"
  | .add128 => pure "i64.add128" | .sub128 => pure "i64.sub128"
  | .mulWide s => pure (signage "i64.mul_wide" s)
  | .vecConst v => do pure (" ".intercalate ("v128.const" :: (← v128Lit v)))
  | .vecUnOp op => need (vecUnOp op) "vector unary operator"
  | .vecBinOp op => need (vecBinOp op) "vector binary operator"
  | .vecTest op => need (vecTest op) "vector test"
  | .vecShift op => need (vecShift op) "vector shift"
  | .vecBitmask s => need (vecBitmask s) "vector bitmask"
  | .vecTernOp op => need (vecTernOp op) "vector ternary operator"
  | .vecBitselect => pure "v128.bitselect"
  | .vecLoad mem op m =>
    pure (" ".intercalate (vecLoad op :: memIdx mem ++ memArg (vecLoadAlign op) m))
  | .vecStore mem m => pure (" ".intercalate ("v128.store" :: memIdx mem ++ memArg 16 m))
  | .vecLoadLane mem w m lane =>
    pure (" ".intercalate (("v128.load" ++ laneBits w ++ "_lane") :: memIdx mem ++
      memArg (laneAlign w) m ++ [toString lane]))
  | .vecStoreLane mem w m lane =>
    pure (" ".intercalate (("v128.store" ++ laneBits w ++ "_lane") :: memIdx mem ++
      memArg (laneAlign w) m ++ [toString lane]))
  | .vecLoadSplat mem w m =>
    pure (" ".intercalate (("v128.load" ++ laneBits w ++ "_splat") :: memIdx mem ++
      memArg (laneAlign w) m))
  | .vecExtract s sg lane => do
    pure ((← need (vecExtract s sg) "extract_lane") ++ " " ++ toString lane)
  | .vecReplace s lane => pure (shape s ++ ".replace_lane " ++ toString lane)
  | .vecSplat s => pure (shape s ++ ".splat")
  | .vecShuffle v =>
    if v.shape = .i8x16 && v.lanes.length = 16 then
      pure (" ".intercalate ("i8x16.shuffle" :: v.lanes))
    else throw "i8x16.shuffle needs sixteen lane indices"
  | .i32WrapI64 => pure "i32.wrap_i64"
  | .i64ExtendI32 s => pure (signage "i64.extend_i32" s)
  | .f32DemoteF64 => pure "f32.demote_f64" | .f64PromoteF32 => pure "f64.promote_f32"
  | .externConvertAny => pure "extern.convert_any"
  | .anyConvertExtern => pure "any.convert_extern"
  | .block .. | .loop .. | .if .. | .tryTable .. | .try .. | .hinted .. | .ifAnnotation ..
  | .sugar .. => throw "not a plain instruction"

/-- One output line: an indentation depth and its text. -/
structure Line where
  depth : Nat
  text : String
  deriving Repr, DecidableEq, Inhabited

/-! ## Layout

Upstream lays out an instruction as a filling box (`Printer.box`) of width 78: each
space between two top-level items (keywords, immediates, parenthesised groups,
annotations) wraps to a new line at the same indentation when the next item does not
fit. `fill` reproduces that decision for items no wider than the line; it does not break
inside a parenthesised group. -/

/-- The right margin of upstream's printer (`Printer.run_channel ~width`). -/
def margin : Nat := 78

/-- Split a rendered instruction into its top-level items: at spaces outside
parentheses and string literals. -/
def items (s : String) : List String :=
  let rec go : List Char → Nat → Bool → Bool → List Char → List String
    | [], _, _, _, cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
    | c :: r, depth, inStr, esc, cur =>
      if inStr then
        go r depth (esc || c != '"') (!esc && c == '\\') (c :: cur)
      else if c == '"' then go r depth true false (c :: cur)
      else if c == '(' then go r (depth + 1) false false (c :: cur)
      else if c == ')' then go r (depth - 1) false false (c :: cur)
      else if c == ' ' && depth == 0 then
        (if cur.isEmpty then [] else [String.ofList cur.reverse]) ++ go r depth false false []
      else go r depth false false (c :: cur)
  go s.toList 0 false false []

/-- The all-or-nothing broken layout of a parenthesised group that does not fit
(upstream's compact list: an `hvbox` indented one column past the parenthesis): the
head on the first line, then one inner item per line, two columns in, the closing
parenthesis after the last. `none` for an item that is not a group of several items. -/
def broken (x : String) : Option (List String) :=
  if x.startsWith "(" && x.endsWith ")" then
    match items ((x.drop 1).dropEnd 1).toString with
    | head :: rest@(_ :: _) =>
      some (("(" ++ head) :: (rest.dropLast.map ("  " ++ ·)) ++
        [("  " ++ rest.getLast! ++ ")")])
    | _ => none
  else none

/-- Greedy fill of items into lines starting at column `col`, as upstream's filling
box: an item goes on the current line when it fits before the margin, else it starts a
new line; an item that does not fit even on a new line is broken (`broken`), and the
next items continue after its last line. -/
def fill (col : Nat) (xs : List String) : List String :=
  let rec go (done : List String) (cur : String) : List String → List String
    | [] => done ++ (if cur.isEmpty then [] else [cur])
    | y :: ys =>
      if !cur.isEmpty && col + cur.length + 1 + y.length ≤ margin then
        go done (cur ++ " " ++ y) ys
      else
        let done := if cur.isEmpty then done else done ++ [cur]
        if col + y.length ≤ margin then go done y ys
        else match broken y with
          | some ls => go (done ++ ls.dropLast) ls.getLast! ys
          | none => go done y ys
  go [] "" xs

/-- The lines of a filled instruction at depth `d`. -/
def fillLines (d : Nat) (parts : List String) : List Line :=
  (fill (2 * d) parts).map (⟨d, ·⟩)

def blockHead (kw : String) (label : Option String) (bt : Option (Target.BlockType Spelling.text)) : List String :=
  kw :: optId label ++ blockType bt

/-! ## Compact layout

Inside a conditional, upstream lays out S-expressions compactly (`Printer.hvbox` with
`Compact`): a list goes on one line when it fits within the margin; otherwise its head
stays on the first line, every item goes on its own line one level in, and the closing
parenthesis follows the last item. A top-level field instead puts its closing
parenthesis on its own line (`topLines`). -/

inductive Doc where
  | atom (s : String)
  | list (head : String) (items : List Doc)
  deriving Repr, Inhabited

mutual
def Doc.flat : Doc → String
  | .atom s => s
  | .list h is => "(" ++ " ".intercalate (h :: Doc.flats is) ++ ")"
def Doc.flats : List Doc → List String
  | [] => []
  | d :: ds => d.flat :: Doc.flats ds
end

/-- Append text to the last line. -/
def appendLast (ls : List Line) (s : String) : List Line :=
  match ls.getLast? with
  | some l => ls.dropLast ++ [{ l with text := l.text ++ s }]
  | none => [⟨0, s⟩]

mutual
/-- Compact layout at depth `d`. -/
def Doc.lines (d : Nat) : Doc → List Line
  | .atom s => [⟨d, s⟩]
  | doc@(.list h is) =>
    if 2 * d + doc.flat.length ≤ margin then [⟨d, doc.flat⟩]
    else appendLast (⟨d, "(" ++ h⟩ :: Doc.linesList (d + 1) is) ")"
def Doc.linesList (d : Nat) : List Doc → List Line
  | [] => []
  | x :: xs => x.lines d ++ Doc.linesList d xs
end

/-- A top-level field: compact items, closing parenthesis on its own line when broken. -/
def Doc.topLines (d : Nat) : Doc → List Line
  | doc@(.list h is) =>
    if 2 * d + doc.flat.length ≤ margin then [⟨d, doc.flat⟩]
    else ⟨d, "(" ++ h⟩ :: Doc.linesList (d + 1) is ++ [⟨d, ")"⟩]
  | .atom s => [⟨d, s⟩]

def cmpOp : Text.CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="

/-- A `(@if …)` condition. -/
def cond : Text.Cond → String
  | .var v => idSpelling v
  | .string bs => quoteBytes ⟨bs.toArray⟩
  | .version a b c => paren [toString a, toString b, toString c]
  | .and cs => paren ("and" :: cs.map cond)
  | .or cs => paren ("or" :: cs.map cond)
  | .not c => paren ["not", cond c]
  | .cmp op a b => paren [cmpOp op, cond a, cond b]

/-- A Wax notation as upstream's Wax WAT prints it (`String`, `Char` in `output.ml`):
`(@string $t? "…" …)` with each part escaped as a string literal, `(@char "c")` with the
character's UTF-8 encoding escaped. -/
def sugarDoc : Sugar TIdx → Doc
  | .string ty parts =>
    .list (" ".intercalate ("@string" :: (ty.map idx).toList))
      (parts.map fun p => .atom (quoteBytes ⟨p.toArray⟩))
  | .char c => .atom (paren ["@char", quote (String.singleton c)])

mutual

/-- The flat lines of one instruction at depth `d`, counted from column 0. -/
def instrLines (d : Nat) : TInstr → Except String (List Line)
  | .block l bt body => do
    pure (fillLines d (blockHead "block" l bt) ++ (← instrsLines (d + 1) body) ++ [⟨d, "end"⟩])
  | .loop l bt body => do
    pure (fillLines d (blockHead "loop" l bt) ++ (← instrsLines (d + 1) body) ++ [⟨d, "end"⟩])
  | .if l bt th el => do
    let thenLines ← instrsLines (d + 1) th
    let elseLines ← instrsLines (d + 1) el
    pure (fillLines d (blockHead "if" l bt) ++ thenLines ++
      (if el.isEmpty then [] else ⟨d, "else"⟩ :: elseLines) ++ [⟨d, "end"⟩])
  | .tryTable l bt cs body => do
    pure (fillLines d (blockHead "try_table" l bt) ++ cs.map (fun c => ⟨d + 1, catchClause c⟩) ++
      (← instrsLines (d + 1) body) ++ [⟨d, "end"⟩])
  | .try l bt body cs ca => do
    let bodyLines ← instrsLines (d + 1) body
    let catchLines ← legacyCatchLines d cs
    let allLines ← match ca with
      | none => pure []
      | some b => do pure (⟨d, "catch_all"⟩ :: (← instrsLines (d + 1) b))
    pure (fillLines d (blockHead "try" l bt) ++ bodyLines ++ catchLines ++ allLines ++
      [⟨d, "end"⟩])
  | .hinted h i => do
    let annots ← hintAnnotations h
    match i with
    | .block .. | .loop .. | .if .. | .tryTable .. | .try .. | .hinted .. | .ifAnnotation ..
    | .sugar .. =>
      pure (annots.map (⟨d, ·⟩) ++ (← instrLines d i))
    | _ => do
      -- The hinted instruction is one unit after its annotations: it stays on their line
      -- when it fits, and otherwise starts a line of its own (upstream's transparent box
      -- around the annotations and the instruction's own box).
      let bare := items (← plain i)
      let col := 2 * d
      let annLine := " ".intercalate annots
      if col + (" ".intercalate (annots ++ bare)).length ≤ margin then
        pure [⟨d, " ".intercalate (annots ++ bare)⟩]
      else if col + annLine.length ≤ margin then
        pure (⟨d, annLine⟩ :: fillLines d bare)
      else pure (fillLines d (annots ++ bare))
  | .sugar _ f _ => pure ((sugarDoc f).lines d)
  | .ifAnnotation c th el => do
    -- `If_annotation` in `output.ml`: each branch's instructions as compact items, a
    -- nested conditional as a nested compact list.
    let thenDoc := Doc.list "@then" (← instrsDocs th)
    let elseDocs ← match el with
      | none => pure []
      | some b => do pure [Doc.list "@else" (← instrsDocs b)]
    pure ((Doc.list ("@if " ++ cond c) (thenDoc :: elseDocs)).lines d)
  | i => do pure (fillLines d (items (← plain i)))

def instrsLines (d : Nat) : List TInstr → Except String (List Line)
  | [] => pure []
  | i :: is => do pure ((← instrLines d i) ++ (← instrsLines d is))

/-- Instructions as compact items of a conditional branch: an instruction line is an
atom; a nested conditional is a list, laid out by `Doc.lines`. -/
def instrsDocs : List TInstr → Except String (List Doc)
  | [] => pure []
  | .ifAnnotation c th el :: is => do
    let thenDoc := Doc.list "@then" (← instrsDocs th)
    let elseDocs ← match el with
      | none => pure []
      | some b => do pure [Doc.list "@else" (← instrsDocs b)]
    pure (Doc.list ("@if " ++ cond c) (thenDoc :: elseDocs) :: (← instrsDocs is))
  | i :: is => do pure (((← instrLines 0 i).map (Doc.atom ·.text)) ++ (← instrsDocs is))

def legacyCatchLines (d : Nat) : List (TIdx × List TInstr) → Except String (List Line)
  | [] => pure []
  | (t, b) :: cs => do
    pure (⟨d, "catch " ++ idx t⟩ :: (← instrsLines (d + 1) b) ++ (← legacyCatchLines d cs))

end

/-- A line as text: two spaces per level of indentation. -/
def Line.render (l : Line) : String :=
  String.ofList (List.replicate (2 * l.depth) ' ') ++ l.text

/-- `instrs` in the unfolded layout at indentation depth `base` (1 for a function
body), each line ended by a newline. -/
def renderInstrs (is : List TInstr) (base : Nat := 1) : Except String String := do
  let ls ← instrsLines base is
  pure (String.join (ls.map fun l => l.render ++ "\n"))

end Silmaril.Wasm.Wax.Full.Wat
