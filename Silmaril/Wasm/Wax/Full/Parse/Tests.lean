module

import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs

/-! # Wax parser tests

Regression checks for `Silmaril.Wasm.Wax.Full.parseString`. Each source is checked against the
reference parser of the released `wax` 0.3.0 binary (`wax format`, which parses without
typing): accepted sources print back with the grouping shown here, rejected ones fail there too.

`sx` prints the parsed AST as an S-expression without source locations, so that the grouping
the precedence rules choose is visible in the expected strings.
-/

namespace Silmaril.Wasm.Wax.Full.ParseTests

open Silmaril.Wasm.Wax.Full

/-! ## S-expression rendering (locations omitted) -/

/-- Join with spaces, inside parentheses. -/
def par (xs : List String) : String := "(" ++ " ".intercalate (xs.filter (· ≠ "")) ++ ")"

/-- An optional item, `_` when absent. -/
def opt {α} (f : α → String) : Option α → String
  | some a => f a
  | none => "_"

/-- `signage`. -/
def sgn : Signage → String
  | .signed => "s" | .unsigned => "u"

/-- `binop`. -/
def binop : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div s => "/" ++ os s
  | .rem s => "%" ++ sgn s | .and => "&" | .or => "|" | .xor => "^" | .shl => "<<"
  | .shr s => ">>" ++ sgn s | .eq => "==" | .ne => "!="
  | .lt s => "<" ++ os s | .gt s => ">" ++ os s
  | .le s => "<=" ++ os s | .ge s => ">=" ++ os s
where
  /-- An optional signage suffix. -/
  os : Option Signage → String
    | some s => sgn s
    | none => ""

/-- `heaptype`. -/
def heap : HeapType → String
  | .type_ x => x.desc | .exact x => "!" ++ x.desc
  | .func => "func" | .noFunc => "nofunc" | .exn => "exn" | .noExn => "noexn"
  | .cont => "cont" | .noCont => "nocont" | .extern => "extern" | .noExtern => "noextern"
  | .any => "any" | .eq => "eq" | .i31 => "i31" | .struct => "struct" | .array => "array"
  | .none => "none"

/-- `reftype`. -/
def rt (r : RefType) : String := "&" ++ (if r.nullable then "?" else "") ++ heap r.typ

/-- `valtype`. -/
def vt : ValType → String
  | .ref r => rt r | .alias a => "%" ++ a.desc
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64" | .v128 => "v128"

/-- `functype`. -/
def ft (f : FuncType) : String :=
  par (f.params.map (fun p => opt (·.desc) p.desc.1 ++ ":" ++ vt p.desc.2)) ++ "->" ++
    par (f.results.map vt)

/-- A numeric type name. -/
def nt : NumType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"

/-- A comparison of a condition. -/
def cmp : CmpOp → String
  | .eq => "=" | .ne => "!=" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="

/-- `casttype`. -/
def ct : CastType → String
  | .valtype v => vt v
  | .functype n s => "&" ++ (if n then "?" else "") ++ "fn" ++ ft s
  | .signedtype t s st => nt t ++ "_" ++ sgn s ++ (if st then "_strict" else "")
  | .ascribed v => ":" ++ vt v

/-- `cond`. -/
partial def cnd : Cond → String
  | .var n => "$" ++ n.desc | .string s => "\"" ++ Parse.bytesToString s.desc ++ "\""
  | .version a b c => s!"v{a}.{b}.{c}"
  | .and l => par ("all" :: l.map cnd) | .or l => par ("any" :: l.map cnd)
  | .not c => par ["not", cnd c] | .cmp op a b => par [cmp op, cnd a, cnd b]

/-- Hints, if any. -/
def hintStr (h : Hints) : String :=
  let b := match h.branch with | some x => s!"likely={x.value}" | none => ""
  let f := match h.freq with | some x => s!"freq={x.value}" | none => ""
  let t := match h.targets with
    | some x => "targets=" ++ ",".intercalate (x.value.map (fun (i, p) => s!"{i.desc}:{p}"))
    | none => ""
  " ".intercalate ([b, f, t].filter (· ≠ ""))

mutual

/-- An instruction. -/
partial def sx : Instr Loc → String
  | .mk d _ h =>
    let s := sxd d
    let hs := hintStr h
    if hs.isEmpty then s else "#[" ++ hs ++ "]" ++ s

/-- A located block. -/
partial def blk (b : Located (List (Instr Loc))) : String := "{" ++ " ".intercalate (b.desc.map sx) ++ "}"

/-- An instruction description. -/
partial def sxd : InstrDesc Loc → String
  | .block l t b => par ["do", opt (·.desc) l, ft t, blk b]
  | .loop l t b => par ["loop", opt (·.desc) l, ft t, blk b]
  | .while_ l c s b => par ["while", opt (·.desc) l, sx c, opt sx s, blk b]
  | .if_ l t c a e => par ["if", opt (·.desc) l, ft t, sx c, blk a, opt blk e]
  | .tryTable l t cs b => par ["try_table", opt (·.desc) l, ft t, blk b, par (cs.map fun
      | .catch x l => x.desc ++ "->" ++ l.desc | .catchRef x l => x.desc ++ "&->" ++ l.desc
      | .catchAll l => "_->" ++ l.desc | .catchAllRef l => "_&->" ++ l.desc)]
  | .try_ l t b cs ca => par ["try_legacy", opt (·.desc) l, ft t, blk b,
      par (cs.map (fun (x, b) => x.desc ++ "=>" ++ blk b)), opt blk ca]
  | .tryCatch l t b arms => par ["try", opt (·.desc) l, ft t, blk b,
      par (arms.map fun | .mk tg r _ body => opt (·.desc) tg ++ (if r then "&" else "") ++ "=>" ++ blk body)]
  | .unreachable => "unreachable" | .nop => "nop" | .hole => "_" | .null => "null"
  | .get x => x.desc
  | .path a b => a.desc ++ "::" ++ b.desc
  | .set x op v => par [(match op with | some o => binop o.desc | none => "") ++ "=", x.desc, sx v]
  | .tee x v => par [":=", x.desc, sx v]
  | .call f a => par ("call" :: sx f :: a.map sx)
  | .tailCall f a => par ("become" :: sx f :: a.map sx)
  | .labelled l v => l.desc ++ ":" ++ sx v
  | .char c => s!"'{c}'"
  | .string t b => (match t with | some x => x.desc ++ "#" | none => "") ++ "\"" ++
      String.ofList (b.map (fun c => Char.ofNat c.toNat)) ++ "\""
  | .int t => t | .float t => t
  | .cast v t => par ["as", sx v, ct t]
  | .castDesc v n d => par ["as_desc", sx v, toString n, sx d]
  | .test v t => par ["is", sx v, rt t]
  | .nonNull v => par ["!", sx v]
  | .struct t fs => par ("struct" :: opt (·.desc) t :: fs.map (fun (x, v) => x.desc ++ ":" ++ opt sx v))
  | .structDefault t => par ["struct_default", opt (·.desc) t]
  | .structDesc d fs => par ("struct_desc" :: sx d :: fs.map (fun (x, v) => x.desc ++ ":" ++ opt sx v))
  | .structDefaultDesc d => par ["struct_default_desc", sx d]
  | .structGet v f => par [".", sx v, f.desc]
  | .getDescriptor v => par [".descriptor", sx v]
  | .structSet v f w => par [".=", sx v, f.desc, sx w]
  | .array t a b => par ["array", opt (·.desc) t, sx a, sx b]
  | .arrayDefault t a => par ["array_default", opt (·.desc) t, sx a]
  | .arrayFixed t l => par ("array_fixed" :: opt (·.desc) t :: l.map sx)
  | .arraySegment t d a b => par ["array_segment", opt (·.desc) t, d.desc, sx a, sx b]
  | .arrayGet a i => par ["[]", sx a, sx i]
  | .arraySet a i v => par ["[]=", sx a, sx i, sx v]
  | .binOp op a b => par [binop op.desc, sx a, sx b]
  | .unOp op a => par [(match op.desc with | .neg => "neg" | .pos => "pos" | .not => "not"), sx a]
  | .let_ ps i => par ["let", par (ps.map (fun (p, t) => opt (·.desc) p ++ ":" ++ opt vt t)), opt sx i]
  | .br l v => par ["br", l.desc, opt sx v]
  | .brIf l v => par ["br_if", l.desc, sx v]
  | .brTable ls v => par ["br_table", par (ls.map (·.desc)), sx v]
  | .dispatch i cs d arms => par ["dispatch", sx i, par (cs.map (·.desc)), d.desc,
      par (arms.map (fun (l, b) => l.desc ++ ":" ++ blk b))]
  | .match_ s arms d => par ["match", sx s, par (arms.map (fun (p, b) =>
      (match p with | .matchCast x t => opt (·.desc) x ++ ":" ++ rt t | .matchNull => "null") ++
        "=>" ++ blk b)), blk d]
  | .brOnNull l v => par ["br_on_null", l.desc, sx v]
  | .brOnNonNull l v => par ["br_on_non_null", l.desc, sx v]
  | .brOnCast l t v => par ["br_on_cast", l.desc, rt t, sx v]
  | .brOnCastFail l t v => par ["br_on_cast_fail", l.desc, rt t, sx v]
  | .brOnCastDescEq l n v d => par ["br_on_cast_desc", l.desc, toString n, sx v, sx d]
  | .brOnCastDescEqFail l n v d => par ["br_on_cast_desc_fail", l.desc, toString n, sx v, sx d]
  | .throw t a => par ("throw" :: t.desc :: a.map sx)
  | .throwRef v => par ["throw_ref", sx v]
  | .contNew t v => par ["cont.new", t.desc, sx v]
  | .contBind a b l => par ("cont.bind" :: a.desc :: b.desc :: l.map sx)
  | .suspend t a => par ("suspend" :: t.desc :: a.map sx)
  | .resume t _ a => par ("resume" :: t.desc :: a.map sx)
  | .resumeThrow t g _ a => par ("resume_throw" :: t.desc :: g.desc :: a.map sx)
  | .resumeThrowRef t _ a => par ("resume_throw_ref" :: t.desc :: a.map sx)
  | .switch t g a => par ("switch" :: t.desc :: g.desc :: a.map sx)
  | .on v hs => par ["on", sx v, toString hs.length]
  | .return_ v => par ["return", opt sx v]
  | .sequence l => par ("seq" :: l.map sx)
  | .select c a b => par ["?", sx c, sx a, sx b]
  | .ifAnnotation c t e => par ["#if", cnd c, blk t, opt blk e]

end

/-- An attribute. -/
def attr (a : Attribute) : String :=
  "#[" ++ a.name ++ opt (fun v => "=" ++ sx v) a.value ++ (match a.guard with | some g => ",if" ++ cnd g.desc | none => "") ++ "]"

/-- A module field. -/
partial def fld : ModuleField Loc → String
  | .type_ r => par ("type" :: r.map (fun m => m.desc.1.desc ++ "=" ++ toString (repr m.desc.2.final)))
  | .typeAlias n t => par ["alias", n.desc, vt t]
  | .func n t s (l, b) as => par (["fn", n.desc, opt (·.desc) t, opt ft s, opt (·.desc) l,
      "{" ++ " ".intercalate (b.map sx) ++ "}"] ++ as.map attr)
  | .global n m t i as => par ("global" :: n.desc :: toString m :: opt vt t :: sx i :: as.map attr)
  | .tag n t s as => par ("tag" :: n.desc :: opt (·.desc) t :: opt ft s :: as.map attr)
  | .memory n _ l p sh d as => par ("memory" :: n.desc :: toString (repr l) :: toString p ::
      toString sh :: toString d.length :: as.map attr)
  | .data n _ i as => par ("data" :: opt (·.desc) n :: toString i.length :: as.map attr)
  | .table n _ r l i as => par ("table" :: n.desc :: rt r :: toString (repr l) :: opt sx i :: as.map attr)
  | .elem n r _ i as => par ("elem" :: n.desc :: rt r :: (i.map sx ++ as.map attr))
  | .import_ m d => par ["import", Parse.bytesToString m.desc, d.desc.id.desc]
  | .importGroup m ds => par ("import_group" :: Parse.bytesToString m.desc :: ds.map (·.desc.id.desc))
  | .moduleAnnotation as => par ("inner" :: as.map attr)
  | .conditional c t e => par ["#if", cnd c, par (t.desc.map (fld ·.desc)), opt (fun e => par (e.desc.map (fld ·.desc))) e]

/-- A whole module, or the error message. -/
def mod (s : String) : String :=
  match parseString s with
  | .ok m => " ".intercalate (m.map (fld ·.desc))
  | .error e => "error: " ++ e.message

/-- The statements of `fn f() { body }`, or the error message. -/
def body (b : String) : String :=
  match parseString ("fn f() { " ++ b ++ " }") with
  | .ok [⟨.func _ _ _ (_, is) _, _⟩] => " ".intercalate (is.map sx)
  | .ok _ => "unexpected module"
  | .error e => "error: " ++ e.message

/-- Whether a source parses. -/
def ok (s : String) : Bool := (parseString s).toBool

/-- Whether `fn f() { body }` parses. -/
def okb (b : String) : Bool := ok ("fn f() { " ++ b ++ " }")

/-! ## Precedence and associativity -/

#guard body "a + b * c;" == "(+ a (* b c))"
#guard body "a - b - c;" == "(- (- a b) c)"
#guard body "a | b ^ c & d;" == "(| a (^ b (& c d)))"
#guard body "a << b + c;" == "(<< a (+ b c))"
#guard body "a == b | c;" == "(== a (| b c))"
#guard !okb "a < b < c;"
#guard !okb "a == b != c;"
#guard body "a ? b : c ? d : e;" == "(? a b (? c d e))"
#guard body "a == b ? c : d;" == "(? (== a b) c d)"
#guard body "-a * b;" == "(* (neg a) b)"
#guard body "-a.b;" == "(neg (. a b))"
#guard body "-a as i32;" == "(as (neg a) i32)"
#guard body "!a!;" == "(not (! a))"
#guard body "a * b as i64;" == "(* a (as b i64))"
#guard body "a as i32 is &any;" == "(is (as a i32) &any)"
#guard body "a.f(x)[i];" == "([] (call (. a f) x) i)"
#guard body "a + s.f = 3 + 4;" == "(+ a (.= s f (+ 3 4)))"
#guard body "a * x := 3 + 4;" == "(* a (:= x (+ 3 4)))"
#guard body "x := a ? b : c;" == "(:= x (? a b c))"
#guard body "a[i] = b[j] = c;" == "([]= a i ([]= b j c))"
#guard body "a + br_if 'l x * 2;" == "(+ a (br_if l (* x 2)))"
#guard body "x = 1 + 2;" == "(= x (+ 1 2))"
#guard body "x += 1;" == "(+= x 1)"
#guard body "x >>u= 1;" == "(>>u= x 1)"

/-! ## Blocks in statement position -/

-- `(`, `[`, `+`, `-`, `!` start a new statement after a block; other operators continue it.
#guard body "do {} + 1; do {} * 2;" == "(do _ ()->() {}) (pos 1) (* (do _ ()->() {}) 2)"
#guard body "do {} (x);" == "(do _ ()->() {}) x"
#guard body "let y = do {} (x);" == "(let (y:_) (call (do _ ()->() {}) x))"
#guard body "if c {} x = 1;" == "(if _ ()->() c {} _) (= x 1)"
#guard !okb "x = 1 y = 2;"
#guard !okb "if a {} else if b {}"
#guard body "'l: loop { br 'l; }" == "(loop l ()->() {(br l _)})"
#guard body "if c => i32 { 1 } else { 2 };" == "(if _ ()->(i32) c {1} {2})"
#guard body "while i < n : (i += 1) { f(i); }" == "(while _ (< i n) (+= i 1) {(call f i)})"
#guard !okb "while c : (do {}) {}"
#guard body "do (i32) -> i64 {};" == "(do _ (_:i32)->(i64) {})"

/-! ## `become` and `dispatch` -/

#guard body "become f(x);" == "(become f x)"
#guard body "become f(x)(y);" == "(become (call f x) y)"
#guard body "become f(x).g(y);" == "(become (. (call f x) g) y)"
#guard !okb "become (f(x));"
#guard !okb "become a + f(x);"
#guard !okb "become #[freq = 2] f(x);"
#guard body "dispatch x ['a, else 'b] { 'a: { } 'b: { } }" ==
  "(dispatch x (a) b (a:{} b:{}))"
#guard body "dispatch x[0] ['a, else 'b] { }" == "(dispatch ([] x 0) (a) b ())"
#guard !okb "dispatch a + b ['x, else 'y] { }"
#guard body "dispatch x [else 'b] {}" == "(dispatch x () b ())"
#guard body "dispatch x['else: do { 0 }] ['if, else 'do] {}" ==
  "(dispatch ([] x (do else ()->() {0})) (if) do ())"

-- Check the entire located tree: the first bracket belongs to the array access.
#guard
  let src := "fn f() { dispatch x['l: do { 0 }] [else 'b] {} }"
  let x : Instr Loc := .ofDesc (.get ⟨"x", ⟨18, 19⟩⟩) ⟨18, 19⟩
  let zero : Instr Loc := .ofDesc (.int "0") ⟨29, 30⟩
  let block : Instr Loc := .ofDesc
    (.block (some ⟨"l", ⟨20, 22⟩⟩) ⟨[], []⟩ ⟨[zero], ⟨27, 32⟩⟩) ⟨20, 32⟩
  let idx : Instr Loc := .ofDesc (.arrayGet x block) ⟨18, 33⟩
  let d : Instr Loc := .ofDesc (.dispatch idx [] ⟨"b", ⟨40, 42⟩⟩ []) ⟨9, 46⟩
  let expected : Module Loc :=
    [⟨.func ⟨"f", ⟨3, 4⟩⟩ none (some ⟨[], []⟩) (none, [d]) [], ⟨0, 48⟩⟩]
  (parseString src).toOption == some expected && (parseBytes src.toUTF8).toOption == some expected

-- The second bracket still needs a default. Fail at its closing `]`, not the block label.
#guard
  let src := "fn f() { dispatch x['l: do { 0 }] ['a] {} }"
  match parseString src, parseBytes src.toUTF8 with
  | .error e, .error e' => e.loc == ⟨37, 38⟩ && e'.loc == e.loc
  | _, _ => false

/-! ## Literals, structs and arrays -/

#guard body "{a | b};" == "(struct a b:_)"
#guard body "{a: 1, b};" == "(struct _ a:1 b:_)"
#guard body "{x};" == "(struct _ x:_)"
#guard body "{};" == "(struct _)"
#guard body "{..};" == "(struct_default _)"
#guard body "{t| ..};" == "(struct_default t)"
#guard body "{t|};" == "(struct t)"
#guard body "{descriptor(d)| a: 1};" == "(struct_desc d a:1)"
#guard body "{descriptor(d)| ..};" == "(struct_default_desc d)"
#guard body "[a | b];" == "(array_fixed a b)"
#guard body "[];" == "(array_fixed _)"
#guard body "[1, 2,];" == "(array_fixed _ 1 2)"
#guard body "[t| 0; n];" == "(array t 0 n)"
#guard body "[t| ..; n];" == "(array_default t n)"
#guard body "[t| d @ 0; n];" == "(array_segment t d 0 n)"
#guard body "(a, b,);" == "(seq a b)"
#guard body "(a);" == "a"
#guard body "(5 : i64);" == "(as 5 :i64)"
#guard body "t#\"ab\";" == "t#\"ab\""
#guard body "'x';" == "'x'"
#guard body "inf; nan; 0x1p3; 1_000;" == "inf nan 0x1p3 1_000"
#guard body "null; _; m::add(a);" == "null _ (call m::add a)"
#guard body "f(offset: 4, tag: t, x);" == "(call f offset:4 tag:t x)"
#guard !okb "();"

/-! ## Casts, tests and branches on types -/

#guard body "a as i32_s_strict;" == "(as a i32_s_strict)"
#guard body "a as &?fn(i32) -> i32;" == "(as a &?fn(_:i32)->(i32))"
#guard body "a as &!t;" == "(as a &!t)"
#guard !okb "a as &!any;"
#guard body "a as ?descriptor(d);" == "(as_desc a true d)"
#guard body "a.descriptor;" == "(.descriptor a)"
#guard body "br_on_cast 'l &?t x;" == "(br_on_cast l &?t x)"
#guard body "br_on_cast_fail 'l descriptor(d) x;" == "(br_on_cast_desc_fail l false x d)"
#guard body "br_on_null 'l x; br_on_non_null 'l x;" == "(br_on_null l x) (br_on_non_null l x)"
#guard body "c.resume(x) on [t -> 'l, u -> switch];" == "(on (call (. c resume) x) 2)"
#guard body "suspend t(1, 2);" == "(suspend t 1 2)"

/-! ## Statements -/

#guard body "let x; let y: i32; let z = 1; let w: i64 = 2; let (a, _: f32) = f();" ==
  "(let (x:_) _) (let (y:i32) _) (let (z:_) 1) (let (w:i64) 2) (let (a:_ _:f32) (call f))"
#guard body "_ = f(); _: i64 = 1;" == "(let (_:_) (call f)) (let (_:i64) 1)"
#guard body "br 'l; br 'l x; br 'l {};" == "(br l _) (br l x) (br l (struct _))"
#guard body "br_table ['a, 'b, else 'c] x;" == "(br_table (a b c) x)"
#guard body "return; return 1;" == "(return _) (return 1)"
#guard body "throw t(1); throw_ref e;" == "(throw t 1) (throw_ref e)"
#guard body "nop; unreachable;;;" == "nop unreachable"
#guard body "'do: do {}" == "(do do ()->() {})"

/-! ## Control blocks -/

#guard body "try { } catch [t -> 'a, t & -> 'b, _ -> 'c, _ & -> 'd];" ==
  "(try_table _ ()->() {} (t->a t&->b _->c _&->d))"
#guard body "try { } catch { t => { } u & => { } ; _ => { } }" ==
  "(try _ ()->() {} (t=>{} u&=>{} _=>{}))"
#guard !okb "try {} catch { _ => {} ; }"
#guard body "try_legacy { } catch { t => { } _ => { } }" ==
  "(try_legacy _ ()->() {} (t=>{}) {})"
#guard body "match x { y: &t => { } &u => { } null => { } _ => { } }" ==
  "(match x (y:&t=>{} _:&u=>{} null=>{}) {})"
#guard !okb "match x { }"

/-! ## Hints -/

#guard body "#[likely] if c {}" == "#[likely=true](if _ ()->() c {} _)"
#guard body "#[unlikely] br_if 'l c;" == "#[likely=false](br_if l c)"
#guard body "#[freq = 4] f(x);" == "#[freq=34](call f x)"
#guard body "#[freq = 0.5] f(x);" == "#[freq=31](call f x)"
#guard body "#[never_opt] f(); #[always_opt] g();" == "#[freq=0](call f) #[freq=127](call g)"
#guard body "#[targets(f: 0.73, g: 0.2)] h(x);" == "#[targets=f:73,g:20](call h x)"
#guard body "#[likely] #[freq = 2] if c {}" == "#[likely=true freq=33](if _ ()->() c {} _)"
#guard body "#[likely, if(x)] if a {}" == "#[likely=true](if _ ()->() a {} _)"
#guard !okb "#[likely] f(x);"
#guard !okb "#[freq = 4] f(x) + 1;"
#guard !okb "#[freq = inf] f(x);"
#guard !okb "#[targets(f: 1.5)] h(x);"
#guard !okb "#[likely] ;"
#guard !okb "#[likely]"
#guard !okb "#[export] f(x);"
#guard body "let y = #[likely] if c {1} else {2};" ==
  "(let (y:_) #[likely=true](if _ ()->() c {1} {2}))"

/-! ## Conditional compilation -/

#guard body "#[if(a)] { f(); } #[else] { g(); }" == "(#if $a {(call f)} {(call g)})"
#guard body "#[if(all(a, not(b), v >= (1, 2, 3)))] { } ; #[else] { }" ==
  "(#if (all $a (not $b) (>= $v v1.2.3)) {} {})"
#guard !okb "#[else] { }"
#guard !okb "#[if(foo(a))] { }"
-- Hexadecimal version components wrap like OCaml's 63-bit `int_of_string` (checked against
-- `wax format` 0.3.0); decimal ones stop at `max_int`.
#guard (match parseString
    "fn f() { #[if(v = (0x4000000000000000, 0x7fffffffffffffff, 4611686018427387903))] { } }" with
  | .ok [⟨.func _ _ _ (_, [i]) _, _⟩] =>
    match i.desc with
    | .ifAnnotation (.cmp .eq (.var _) (.version a b c)) _ _ =>
      a == -4611686018427387904 && b == -1 && c == 4611686018427387903
    | _ => false
  | _ => false)
#guard !okb "#[if(v = (4611686018427387904, 0, 0))] { }"
#guard !okb "#[if(v = (0x8000000000000000, 0, 0))] { }"
#guard !okb "#[if(not(a, b))] { }"
#guard mod "#[if(x = \"s\")] { fn f() {} } #[else] { const c = 1; }" ==
  "(#if (= $x \"s\") ((fn f _ ()->() _ {})) ((global c false _ 1)))"

/-! ## Module fields -/

#guard mod "type t = i32; type s = { a: mut i8, b: &?t }; type a = [i16];" ==
  "(alias t i32) (type s=true) (type a=true)"
#guard mod "rec { type a = open { .. , x: i32 }; type b : a = describes a descriptor c fn(i32); }" ==
  "(type a=false b=true)"
#guard mod "type k = cont f;" == "(type k=true)"
#guard mod "#[export = \"f\", if(not(p))] fn f(x: i32, i64) -> (i32, f64) 'l: { }" ==
  "(fn f _ (x:i32 _:i64)->(i32 f64) l {} #[export=\"f\",if(not $p)])"
#guard mod "fn f: t {}" == "(fn f t _ _ {})"
#guard !ok "fn f {}"
#guard !ok "fn f!() {}"
#guard mod "import \"m\" fn f!: t;" == "(import m f)"
#guard !ok "import \"m\" fn f!: !t;"
#guard mod "import \"m\" { #[import = \"g\"] fn f(); let x: i32; tag e(); memory m: i64 [1, 2] pagesize 1 shared; table t: &func [1]; }" ==
  "(import_group m f x e m t)"
#guard mod "let g: i32 = 0; const c = 1;" == "(global g true i32 0) (global c false _ 1)"
#guard mod "tag e: t; tag f(i32);" == "(tag e t _) (tag f _ (_:i32)->())"
#guard !ok "tag e;"
#guard mod "memory m: i32 [1] pagesize 65536 { data _ @ [0] = \"a\" ++ [i8: 1, -2]; data d @ [4]; }" ==
  "(memory m some (1, none) (some 16) false 2)"
#guard !ok "memory m: i32 pagesize 3;"
#guard !ok "memory m: i16;"
#guard !ok "memory m: i32 [18446744073709551616];"
#guard mod "memory m: i32 [0xFFFFFFFFFFFFFFFF];" == "(memory m some (18446744073709551615, none) none false 0)"
#guard mod "data d = [v128: i32x4(1, 2, 3, 4)]; data _ @ m [0] = [f32: 1.5, nan, -inf];" ==
  "(data d 1) (data _ 1)"
#guard !ok "data d = [v128: 1];"
#guard !ok "data d = [i32: i32x4(1)];"
#guard !ok "data d = [u8: 1];"
#guard mod "table t: i64 &func [1, 2] = null; elem e: &func = [f, g]; elem e2: &func @ t [0] = [f];" ==
  "(table t &func some (1, some 2) null) (elem e &func f g) (elem e2 &func f)"
#guard mod "#![module = \"m\"] #![feature = \"custom-descriptors\"]" ==
  "(inner #[module=\"m\"]) (inner #[feature=\"custom-descriptors\"])"
#guard !ok "#[export] type t = i32;"
#guard mod ";;" == ""
#guard !ok "fn f() {} }"

/-! ## Value boundaries (checked against `wax format` 0.3.0)

Version components are OCaml `int`s: decimal up to `max_int = 2^62 - 1`, hexadecimal up to
`2^63 - 1` with wrap-around from `2^62`. String values are bytes. -/

/-- The first statement's condition in `fn f() { … }`. -/
def firstCond (b : String) : Option Cond :=
  match parseString ("fn f() { " ++ b ++ " }") with
  | .ok [⟨.func _ _ _ (_, i :: _) _, _⟩] =>
    match i.desc with
    | .ifAnnotation c _ _ => some c
    | _ => none
  | _ => none

#guard firstCond "#[if(v = (4611686018427387903, 0x3fff_ffff_ffff_ffff, 0x4000_0000_0000_0000))] {}" ==
  some (.cmp .eq (.var ⟨"v", ⟨14, 15⟩⟩)
    (.version 4611686018427387903 4611686018427387903 (-4611686018427387904)))
#guard (firstCond "#[if(x = \"\\xff\")] {}").map (fun
    | .cmp _ _ (.string s) => s.desc
    | _ => []) == some [0xff]
#guard (firstCond "#[if(x = \"\\u{e9}\")] {}").map (fun
    | .cmp _ _ (.string s) => s.desc
    | _ => []) == some [0xc3, 0xa9]

/-- The module names of a source's imports. -/
def importNames (src : String) : List (List UInt8) :=
  match parseString src with
  | .ok m => m.filterMap fun f => match f.desc with
    | .import_ n _ => some n.desc
    | .importGroup n _ => some n.desc
    | _ => none
  | .error _ => []

#guard importNames "import \"\\xff\\x00a\" { fn f(); } import \"\\u{e9}\" fn g();" ==
  [[0xff, 0x00, 0x61], [0xc3, 0xa9]]

end Silmaril.Wasm.Wax.Full.ParseTests
