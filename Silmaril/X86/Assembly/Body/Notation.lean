module

public import Silmaril.X86.Assembly.Body.Defs
public meta import Silmaril.X86.Assembly.Body.Defs
public import Silmaril.X86.Assembly.Notation.Defs

/-! Checked string literals for the straight-line x86-64 register profile.

Three entry points, all producing `Literal source` with identical kernel proofs
and bytes.

```lean
-- Form 0: original single-string form (unchanged)
def a := x86body% "mov eax, edi\nxor ecx, ecx\nret"

-- Form 1: bracketed list of quoted lines
def b := x86body% ["mov eax, edi", "xor ecx, ecx", "ret"]

-- Form 2: bare inline-assembly block (space / newline-separated)
def c := x86asm% {
  mov eax, edi
  xor ecx, ecx
  ret
}
```

The list form attributes parse errors to the offending string literal.  The
bare form catches malformed operand patterns at Lean parse time via the
`x86BodyLine` syntax category; profile and round-trip errors are reported at
the block keyword.

The source for `Literal` is the newline-joined string in both new forms, so
`.bytes`, `.listing`, and `.report` behave identically to Form 0.
-/

public meta section

namespace Silmaril.X86.Assembly.Body

open Lean

-- ---------------------------------------------------------------------------
-- Form 0: original single-string literal (unchanged)
-- ---------------------------------------------------------------------------

/-- Assemble Intel-style text with the canonical encoder and check the whole-body round trip. -/
macro "x86body% " source:str : term => do
  match validate source.getString with
  | .error message => Macro.throwErrorAt source s!"x86 body: {message}"
  | .ok () =>
    `(term| ({
      instructions := x86% $source
      parses := by rfl
      profile := by rfl
      roundTrip := by decide +kernel
    } : Literal $source))

-- ---------------------------------------------------------------------------
-- Helper: build a Literal term from a known-valid joined source string.
-- The caller must have already run `validate`; this only builds the syntax.
-- ---------------------------------------------------------------------------

private def literalTermFromSource (source : String) : MacroM (TSyntax `term) := do
  let src : TSyntax `str := ⟨Syntax.mkStrLit source⟩
  `(term| ({
      instructions := x86% $src
      parses := by rfl
      profile := by rfl
      roundTrip := by decide +kernel
    } : Literal $src))

-- ---------------------------------------------------------------------------
-- Form 1: bracketed list of quoted lines
--   x86body% ["mov eax, edi", "xor ecx, ecx", "ret"]
--
-- Each element is exactly one instruction line (blank lines and `;`-comments
-- are skipped, same as the single-string form).  Parse errors are attributed
-- to the offending string literal.  Profile and round-trip errors carry the
-- instruction index from `checkProfile` and are reported at the bracket.
-- ---------------------------------------------------------------------------

/-- Assemble a bracketed list of quoted instruction lines.
Each string is one instruction (blank lines and `;`-comments are accepted).
Parse errors point at the offending string; profile errors name the instruction index. -/
macro "x86body% " "[" lines:str,* "]" : term => do
  let elems := lines.getElems
  -- Per-element parse check: catch line errors at the right string literal.
  for stx in elems do
    let text := stx.getString
    let active := tokenizeChars (text.toList.takeWhile (· != ';')) [] []
    unless active.isEmpty do
      match parseLine active with
      | .error msg => Macro.throwErrorAt stx s!"x86 body: {msg}"
      | .ok _ => pure ()
  -- Join and run full validation (profile + round-trip preflight).
  let source := String.intercalate "\n" (elems.toList.map (·.getString))
  match validate source with
  | .error msg => Macro.throwError s!"x86 body: {msg}"
  | .ok () => literalTermFromSource source

-- ---------------------------------------------------------------------------
-- Form 2: bare inline-assembly block
--   x86asm% { mov eax, edi  xor ecx, ecx  ret }   -- on one line
-- or
--   x86asm% {                                       -- multi-line
--     mov eax, edi
--     xor ecx, ecx
--     ret
--   }
--
-- Instructions are separated by whitespace (spaces or newlines).  No explicit
-- separator token is required between instructions because each `x86BodyLine`
-- rule consumes a fixed number of tokens and cannot be confused with the start
-- of the next instruction.
--
-- Supported `x86BodyLine` forms (register-only subset):
--   ret
--   mnemonic dst, src          -- binary reg-reg (mov, xor, add, …)
--   mnemonic dst, immW N       -- binary with non-negative immediate (imm32/imm8 N)
--   mnemonic dst, immW - N     -- binary with negative immediate (imm32 -1, …)
--
-- Hex literals (0x…) are a single Lean numeric token; `0xffffffff` works
-- without special treatment.  Signed immediates outside the 32-bit range are
-- caught by the validator.  Instructions whose operand shape lies outside
-- these four rules (memory operands, three-operand forms, label references,
-- shifts, conditional jumps) must use a string form.  Using a string form does
-- not bypass the decoder or profile: all three entry points apply the same
-- `Assembly.parse` grammar and `checkProfile` restrictions.
--
-- Missing comma: Lean's parser raises a parse error (no matching x86BodyLine
-- rule) before the macro runs.  Profile violations are reported at the
-- `x86asm%` keyword with the one-based instruction index from `checkProfile`.
-- ---------------------------------------------------------------------------

/-- A single bare assembly instruction for the register-body profile.
Declared in parser-priority order: more specific forms (with more tokens) are
listed after less specific ones so that Lean's higher-numbered-wins heuristic
prefers the longer match. -/
declare_syntax_cat x86BodyLine

-- Nullary: ret (and reserved keywords endbr64, ud2, leave — same shape)
syntax (name := x86BodyLineRet)    "ret"                           : x86BodyLine
-- Binary reg-reg:   mnemonic dst, src
syntax (name := x86BodyLineBinRR)  ident ident "," ident           : x86BodyLine
-- Binary reg-imm (non-negative):  mnemonic dst, immW N
syntax (name := x86BodyLineBinRI)  ident ident "," ident num       : x86BodyLine
-- Binary reg-imm (negative):      mnemonic dst, immW - N
syntax (name := x86BodyLineBinRIN) ident ident "," ident "-" num   : x86BodyLine

/-- Reconstruct the assembly-language source string for a single bare line. -/
private def x86BodyLineStr (stx : TSyntax `x86BodyLine) : MacroM String := do
  match stx with
  | `(x86BodyLine| ret) => return "ret"
  | `(x86BodyLine| $mn:ident $dst:ident , $src:ident) =>
    return s!"{mn.getId} {dst.getId}, {src.getId}"
  | `(x86BodyLine| $mn:ident $dst:ident , $pfx:ident $n:num) =>
    return s!"{mn.getId} {dst.getId}, {pfx.getId} {n.getNat}"
  | `(x86BodyLine| $mn:ident $dst:ident , $pfx:ident - $n:num) =>
    return s!"{mn.getId} {dst.getId}, {pfx.getId} -{n.getNat}"
  | _ => Macro.throwError "x86 body: unrecognised bare instruction form"

/-- Assemble a bare inline-assembly block.
Instructions are whitespace-separated; no explicit separator is required.
Operand-shape errors are caught by Lean's parser; profile errors name the instruction index. -/
macro "x86asm% " "{" lines:x86BodyLine* "}" : term => do
  -- Reconstruct each line, then run an individual parse check for precise error
  -- attribution on lines that reconstruct a known-bad string.
  let mut lineStrs : Array String := #[]
  for stx in lines do
    let s ← x86BodyLineStr stx
    -- The reconstructed string should always parse; this guard catches internal
    -- inconsistencies and surfaces them at the right source location.
    match parseLine (tokenizeChars s.toList [] []) with
    | .error msg => Macro.throwErrorAt stx s!"x86 body: {msg}"
    | .ok _ => lineStrs := lineStrs.push s
  let source := String.intercalate "\n" lineStrs.toList
  match validate source with
  | .error msg => Macro.throwError s!"x86 body: {msg}"
  | .ok () => literalTermFromSource source

end Silmaril.X86.Assembly.Body
