module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Rendering the full Wax AST as source text (slice 1)

`render : Module Loc → Except String String` prints a module as Wax source. It follows the
printer of Wax `v0.3.0` (`src/lib-wax/output.ml`) and the grammar `src/lib-wax/parser.mly`:

* **Precedence.** It uses the operator table of the language guide (`docs/src/language.md`,
  "Operator Precedence"). From tightest to loosest:
  - postfix: field, call, index;
  - unary;
  - `as`;
  - `*`, `/`, `%`;
  - `+`, `-`;
  - shifts;
  - `&`;
  - `^`;
  - `|`;
  - comparisons (non-associative);
  - `?:` (right-associative);
  - assignment (right-associative).
* **Parentheses.** An operand is parenthesized exactly when its own level is looser than its
  position requires. Left-associative operators take their right operand one level tighter.
  There is one exception, for both field accesses and method calls: an integer literal used as
  the receiver of `.field` or `.method(…)` is parenthesized, as in `(5).f` or `(5).rotl(x)`.
  Written bare, `5.rotl` would lex as the float `5.` followed by `rotl` (longest match), and the
  text would not parse back. This is a printer choice only. The lexer and parser are unchanged,
  and the parser reads `(5)` back as the literal itself.
* **Statements starting with a block.** A statement whose expression begins with a block,
  loop, `if` or labelled construct, without being that construct, is parenthesized. Otherwise
  the block's `}` would end the statement, as upstream's printer also avoids.
* **Statements** end with `;`. Bodies are indented four spaces per level.

Slice 1 renders what `Decompile.Convert` produces:
- literals, names, holes and ascriptions;
- unary and binary operators, casts, method calls, calls and `?:`;
- integer literals labelled `offset` or `align` in memory calls;
- `let`, assignments and tees;
- branches and `return`;
- `do`, `loop` and `if`;
- type, import, global and function fields with attributes;
- plain memory fields: an address type and explicit limits, with attributes but no page size,
  `shared` flag or data.

Any other construct is an error naming it.
-/

namespace Silmaril.Wasm.Wax.Full.Render

abbrev R := Except String

def unsupported {α : Type} (what : String) : R α := throw s!"render: {what} not supported yet"

/-! ## Lexical pieces -/

/-- A string literal: printable ASCII except `"` and `\` verbatim, every other byte `\xNN`. -/
def stringLit (bytes : List UInt8) : String :=
  let hex (n : Nat) : String :=
    let s := String.ofList (Nat.toDigits 16 n)
    if s.length < 2 then "0" ++ s else s
  "\"" ++ String.join (bytes.map fun b =>
    if b == 0x22 || b == 0x5C then s!"\\x{hex b.toNat}"
    else if 0x20 ≤ b && b < 0x7F then (Char.ofNat b.toNat).toString
    else s!"\\x{hex b.toNat}") ++ "\""

def heapType : HeapType → R String
  | .func => pure "func" | .noFunc => pure "nofunc" | .exn => pure "exn"
  | .noExn => pure "noexn" | .cont => pure "cont" | .noCont => pure "nocont"
  | .extern => pure "extern" | .noExtern => pure "noextern" | .any => pure "any"
  | .eq => pure "eq" | .i31 => pure "i31" | .struct => pure "struct" | .array => pure "array"
  | .none => pure "none" | .type_ x => pure x.desc | .exact x => pure s!"!{x.desc}"

def valType : ValType → R String
  | .i32 => pure "i32" | .i64 => pure "i64" | .f32 => pure "f32" | .f64 => pure "f64"
  | .v128 => pure "v128"
  | .ref ⟨n, h⟩ => do pure ((if n then "&?" else "&") ++ (← heapType h))
  | .alias x => pure x.desc

def resultType : List ValType → R String
  | [t] => valType t
  | ts => do pure ("(" ++ ", ".intercalate (← ts.mapM valType) ++ ")")

/-- `(params) -> results`, with parameter names when present. -/
def funcType (ft : FuncType) : R String := do
  let ps ← ft.params.mapM fun p => do
    let t ← valType p.desc.2
    pure (match p.desc.1 with | some x => s!"{x.desc}: {t}" | none => t)
  let rs ← if ft.results.isEmpty then pure "" else do pure s!" -> {← resultType ft.results}"
  pure ("(" ++ ", ".intercalate ps ++ ")" ++ rs)

/-- A block type after `do`/`loop`, or after `=>` of `if` (`none` when empty). -/
def blockType (ft : FuncType) : R (Option String) := do
  match ft.params, ft.results with
  | [], [] => pure none
  | [], [t] => pure (some (← valType t))
  | _, _ => pure (some (← funcType ft))

def signage : Signage → String
  | .signed => "s"
  | .unsigned => "u"

def numType : NumType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"

def castType : CastType → R String
  | .valtype t => valType t
  | .signedtype t s strict => pure s!"{numType t}_{signage s}{if strict then "_strict" else ""}"
  | .functype _ _ => unsupported "function cast types"
  | .ascribed t => valType t

/-! ## Operators -/

def indent (n : Nat) : String := String.ofList (List.replicate (4 * n) ' ')

/-- A braced block at indentation `n` around rendered statements `ss`. -/
def braced (n : Nat) (ss : String) : String :=
  if ss.isEmpty then "{}" else "{\n" ++ ss ++ indent n ++ "}"

/-- Precedence levels, tighter binds higher. -/
def pPostfix : Nat := 13
def pUnary : Nat := 12
def pAs : Nat := 11
def pMul : Nat := 10
def pAdd : Nat := 9
def pShift : Nat := 8
def pAnd : Nat := 7
def pXor : Nat := 6
def pOr : Nat := 5
def pCmp : Nat := 4
def pSelect : Nat := 3
def pAssign : Nat := 2
/-- Statement-like expressions (branches, `return`, `let`): only at statement level. -/
def pStmt : Nat := 1

def binOp : BinOp → String × Nat
  | .add => ("+", pAdd) | .sub => ("-", pAdd) | .mul => ("*", pMul)
  | .div none => ("/", pMul) | .div (some s) => (s!"/{signage s}", pMul)
  | .rem s => (s!"%{signage s}", pMul)
  | .and => ("&", pAnd) | .or => ("|", pOr) | .xor => ("^", pXor) | .shl => ("<<", pShift)
  | .shr s => (s!">>{signage s}", pShift)
  | .eq => ("==", pCmp) | .ne => ("!=", pCmp)
  | .lt s => ("<" ++ (s.map signage).getD "", pCmp)
  | .gt s => (">" ++ (s.map signage).getD "", pCmp)
  | .le s => ("<=" ++ (s.map signage).getD "", pCmp)
  | .ge s => (">=" ++ (s.map signage).getD "", pCmp)

def unOp : UnOp → String
  | .neg => "-" | .pos => "+" | .not => "!"

def paren (need : Bool) (s : String) : String := if need then "(" ++ s ++ ")" else s

/-- Whether an expression is block-shaped (a `do`, `loop`, `if` or `while`). -/
def isBlockLike {ι : Type} : Instr ι → Bool
  | .mk (.block ..) _ _ | .mk (.loop ..) _ _ | .mk (.if_ ..) _ _ | .mk (.while_ ..) _ _ => true
  | _ => false

/-- An integer literal. As a `.field` / `.method` receiver it must be parenthesized, since a bare
numeral followed by `.` lexes as a float (`5.rotl` reads as `5.` then `rotl`). -/
def isIntLit {ι : Type} : Instr ι → Bool
  | .mk (.int _) _ _ => true
  | _ => false

/-- The leftmost operand position of an expression starts with a block-shaped expression. -/
def startsWithBlock {ι : Type} : Instr ι → Bool
  | .mk (.binOp _ a _) _ _ | .mk (.cast a _) _ _ | .mk (.structGet a _) _ _
  | .mk (.select a _ _) _ _ => isBlockLike a || startsWithBlock a
  | .mk (.call f _) _ _ => isBlockLike f || startsWithBlock f
  | _ => false

/-! ## Expressions and statements -/

mutual
/-- Render `e` at a position requiring level `p`; `n` is the indentation. -/
def expr (n p : Nat) : Instr Loc → R String
  | .mk d _ _ => desc n p d

def desc (n p : Nat) : InstrDesc Loc → R String
  | .hole => pure "_"
  | .nop => pure "nop"
  | .unreachable => pure "unreachable"
  | .int s | .float s => pure s
  | .get x => pure x.desc
  | .unOp o a => do
    let s ← expr n pUnary a
    -- `- -x` and `-(-1)`: keep nested prefix operators apart
    let s := if s.startsWith "-" || s.startsWith "+" || s.startsWith "!" then s!"({s})" else s
    pure (paren (p > pUnary) (unOp o.desc ++ s))
  | .binOp o a b => do
    let (sym, q) := binOp o.desc
    let l ← expr n (if q == pCmp then q + 1 else q) a
    let r ← expr n (q + 1) b
    pure (paren (p > q) s!"{l} {sym} {r}")
  | .cast a (.ascribed t) => do pure s!"({← expr n pAssign a} : {← valType t})"
  | .cast a t => do pure (paren (p > pAs) s!"{← expr n pAs a} as {← castType t}")
  | .structGet a x => do
    let r ← expr n pPostfix a
    pure (paren (p > pPostfix) s!"{paren (isIntLit a) r}.{x.desc}")
  | .call f args => do
    let fs ← expr n pPostfix f
    let as ← exprs n args
    pure (paren (p > pPostfix) s!"{fs}({", ".intercalate as})")
  | .labelled k (.mk (.int s) _ _) =>
    if k.desc == "offset" || k.desc == "align" then pure s!"{k.desc}: {s}"
    else unsupported "this argument label"
  | .select c a b => do
    let s := s!"{← expr n (pCmp) c} ? {← expr n pSelect a} : {← expr n pSelect b}"
    pure (paren (p > pSelect) s)
  | .set x none v => do pure (paren (p > pAssign) s!"{x.desc} = {← expr n pAssign v}")
  | .set _ (some _) _ => unsupported "compound assignment"
  | .tee x v => do pure (paren (p > pAssign) s!"{x.desc} := {← expr n pAssign v}")
  | .let_ [(none, none)] (some v) => do pure s!"_ = {← expr n pAssign v}"
  | .let_ [(none, some t)] (some v) => do pure s!"_: {← valType t} = {← expr n pAssign v}"
  | .let_ [(some x, some t)] none => do pure s!"let {x.desc}: {← valType t}"
  | .let_ [(some x, some t)] (some v) => do
    pure s!"let {x.desc}: {← valType t} = {← expr n pAssign v}"
  | .let_ [(some x, none)] (some v) => do pure s!"let {x.desc} = {← expr n pAssign v}"
  | .let_ _ _ => unsupported "this form of let"
  | .return_ none => pure "return"
  | .return_ (some v) => do pure (paren (p > pStmt) s!"return {← expr n pAssign v}")
  | .br l none => pure (paren (p > pStmt) s!"br '{l.desc}")
  | .br l (some v) => do pure (paren (p > pStmt) s!"br '{l.desc} {← expr n pAssign v}")
  | .brIf l c => do pure (paren (p > pStmt) s!"br_if '{l.desc} {← expr n pAssign c}")
  | .brTable ls c => do
    match ls.reverse with
    | d :: rest =>
      let labels := (rest.reverse.map fun l => s!"'{l.desc}, ") ++ [s!"else '{d.desc}"]
      pure (paren (p > pStmt) s!"br_table [{String.join labels}] {← expr n pAssign c}")
    | [] => unsupported "empty br_table"
  | .block l ty b => do
    let bt := ((← blockType ty).map (" " ++ ·)).getD ""
    pure s!"{label l}do{bt} {braced n (← stmts (n + 1) b.desc)}"
  | .loop l ty b => do
    let bt := ((← blockType ty).map (" " ++ ·)).getD ""
    pure s!"{label l}loop{bt} {braced n (← stmts (n + 1) b.desc)}"
  | .if_ l ty c t e => do
    let bt := ((← blockType ty).map (" => " ++ ·)).getD ""
    let cs ← expr n pAssign c
    let es ← match e with
      | none => pure ""
      | some e => do pure s!" else {braced n (← stmts (n + 1) e.desc)}"
    pure s!"{label l}if {cs}{bt} {braced n (← stmts (n + 1) t.desc)}{es}"
  | .string none bytes => pure (stringLit bytes)
  | .sequence os => do pure ("(" ++ ", ".intercalate (← exprs n os) ++ ")")
  | _ => unsupported "this instruction"
where
  label (l : Option Label) : String := (l.map fun l => s!"'{l.desc}: ").getD ""

/-- Call arguments. -/
def exprs (n : Nat) : List (Instr Loc) → R (List String)
  | [] => pure []
  | a :: as => do pure ((← expr n pAssign a) :: (← exprs n as))

/-- Statements, one per line, at indentation `n`. -/
def stmts (n : Nat) : List (Instr Loc) → R String
  | [] => pure ""
  | s :: ss => do
    let t ← expr n pStmt s
    let t := if startsWithBlock s then s!"({t})" else t
    pure (indent n ++ t ++ ";\n" ++ (← stmts n ss))
end

/-! ## Module fields -/

def attr (a : Attribute) : R String := do
  if a.guard.isSome then unsupported "guarded attributes"
  match a.value with
  | none => pure s!"#[{a.name}]"
  | some v => pure s!"#[{a.name} = {← expr 0 pAssign v}]"

def attributes (as : List Attribute) : R String := do
  pure (String.join ((← as.mapM attr).map (· ++ "\n")))

def subType (s : SubType) : R String := do
  if s.supertype.isSome || !s.final || s.descriptor.isSome || s.describes.isSome then
    unsupported "open types, supertypes and descriptors"
  match s.typ with
  | .func ft => do pure s!"fn{← funcType ft}"
  | _ => unsupported "struct, array and continuation types"

def memoryDecl (x : Ident) (aty : AddrType) (lo : UInt64) (hi : Option UInt64) : String :=
  let a := match aty with | .i32 => "i32" | .i64 => "i64"
  let lim := match hi with
    | none => s!"[{lo.toNat}]"
    | some h => s!"[{lo.toNat}, {h.toNat}]"
  s!"memory {x.desc}: {a} {lim};"

def importDecl (d : ImportDecl) : R String := do
  let attrs ← attributes d.attributes
  match d.kind with
  | .func t none false =>
    pure (attrs ++ s!"fn {d.id.desc}" ++ ((t.map fun t => s!": {t.desc}").getD "") ++ ";")
  | .global isMut t => do pure (attrs ++ s!"{if isMut then "let" else "const"} {d.id.desc}: {← valType t};")
  | .memory aty (some (lo, hi)) none false => pure (attrs ++ memoryDecl d.id aty lo hi)
  | _ => unsupported "this import"

def field : ModuleField Loc → R String
  | .type_ [⟨(x, s), _⟩] => do pure s!"type {x.desc} = {← subType s};\n"
  | .type_ _ => unsupported "recursion groups"
  | .import_ m d => do pure s!"import {stringLit m.desc} {← importDecl d.desc}\n"
  | .global x isMut t init attrs => do
    let ts ← match t with
      | some t => do pure s!": {← valType t}"
      | none => pure ""
    pure s!"{← attributes attrs}{if isMut then "let" else "const"} {x.desc}{ts} = {← expr 0 pAssign init};\n"
  | .func x t sign (l, body) attrs => do
    let ts := (t.map fun t => s!": {t.desc}").getD ""
    let ss ← match sign with
      | some s => funcType s
      | none => pure ""
    let ls := (l.map fun l => s!"'{l.desc}: ").getD ""
    pure s!"{← attributes attrs}fn {x.desc}{ts}{ss} {ls}{braced 0 (← stmts 1 body)}\n"
  | .memory x aty (some (lo, hi)) none false [] attrs => do
    pure ((← attributes attrs) ++ memoryDecl x aty lo hi ++ "\n")
  | _ => unsupported "this module field"

/-- **Render** a module as Wax source text. -/
def render (m : Module Loc) : R String := do
  pure (String.join (← m.mapM fun f => field f.desc))

end Silmaril.Wasm.Wax.Full.Render
