# Checked x86-64 assembly literals

Import `Silmaril.X86.Assembly.Body.Notation` and name an `x86body%` or
`x86asm%` term with an ordinary Lean definition.  Three entry points are
available; all produce the same `Literal source` with identical kernel proofs
and bytes.

```lean
import Silmaril.X86.Assembly.Body.Notation

-- Form 0: original single-string form:
def a := x86body% "mov eax, edi\nxor ecx, ecx\nret"

-- Form 1: bracketed list of quoted lines:
def b := x86body% ["mov eax, edi", "xor ecx, ecx", "ret"]

-- Form 2: bare inline-assembly block (whitespace-separated):
def c := x86asm% {
  mov eax, edi
  xor ecx, ecx
  ret
}

#eval IO.println a.report   -- same output for b and c
```

```text
Source
mov eax, edi
xor ecx, ecx
ret

Offset | Bytes | Decoded
+0 | 89 f8 | mov eax, edi
+2 | 31 c9 | xor ecx, ecx
+4 | c3 | ret
```

Use `.instructions` for the parsed `Ext.Instr` list, `.bytes` for the
canonical bytes, and `.listing` for decoded instructions with byte offsets
and sizes.

## Accepted source

Write lowercase Intel-style assembly, destination first, with one
instruction per line. Blank lines and text after a semicolon are ignored.
The literal uses the existing `Assembly.parse` grammar and admits these
forms:

| Form | Operands and encoding |
| --- | --- |
| `mov dst, src` | `dst` is `eax`, `ecx` or `edx`. `src` is any 32-bit GPR, including `r8d`–`r15d`. The canonical encoder uses opcode `89`, with REX as needed. |
| `mov dst, imm32 N` | Same destinations. Decimal or lowercase `0x` hexadecimal, optionally signed, in `[-2^31, 2^32 - 1]`. The immediate is four little-endian bytes; the write zero-extends into the 64-bit register. |
| `xor dst, dst` | The same scratch register in both positions, encoded with opcode `31`. The write clears the full register and has the modeled XOR flag effects. |
| `ret` | A single operand-free near return (`c3`) ends the body. |

**All three entry points share the same profile restrictions.**  Using the
list or bare-block form does not unlock memory operands, labels, directives,
relocations, or jumps/calls.  Those are rejected by the existing
`Assembly.parse` grammar and `checkProfile` regardless of which notation is
used.  The decoder and profile checks are always applied; there is no
bypass.

The parser reports source line numbers in the string forms.  The narrower
literal profile reports a one-based instruction index (counting only
instruction lines).

## Multi-line entry points

### Form 1: bracketed list (`x86body%[...]`)

Each element is one instruction string; blank strings and `;`-comments are
silently skipped (same rules as the single-string form).  Parse errors are
reported at the offending string literal — note that unlike the single-string
form, there is **no "line N:" prefix** because individual lines are checked
via `parseLine` rather than the full multi-line `parse`.  Profile errors
(wrong register, missing `ret`, etc.) include a one-based index and are
reported at the bracket syntax.

```lean
def copyAndClear := x86body% [
  "mov eax, edi",
  "xor ecx, ecx",   -- clear scratch register
  "ret"
]
```

### Form 2: bare inline-assembly block (`x86asm%{...}`)

Instructions are written without quote marks and separated by whitespace or
newlines.  The `{...}` delimiter is **not** indentation-sensitive; Lean's
lexer discards all whitespace between tokens, so adjacent instructions on
one line and instructions on separate lines are equivalent.  No explicit
separator token (`,` or `;`) is required or supported between instructions.

```lean
-- All on one line; equivalent to multi-line form:
def returnOne := x86asm% { mov eax, imm32 1  ret }

-- Multi-line form:
def returnOne' := x86asm% {
  mov eax, imm32 1
  ret
}
```

The `x86BodyLine` syntax category governs each instruction.  Lean's parser
catches malformed operand shapes before the macro runs; a missing operand
comma or unrecognised token count is a Lean parse error.  Profile errors are
reported at the `x86asm%` keyword with a one-based instruction index.

Supported `x86BodyLine` forms (register-only subset):

| Lean syntax (bare) | Example | Notes |
| --- | --- | --- |
| `ret` | `ret` | Nullary; ends the body |
| `ident ident, ident` | `mov eax, edi` | Binary reg–reg |
| `ident ident, ident N` | `mov eax, imm32 1` | With non-negative immediate (`N` is a Lean numeric literal) |
| `ident ident, ident - N` | `mov eax, imm32 - 1` | With negative immediate; note space around `-` |

Hex literals (`0x…`) are a single Lean numeric token and need no special
treatment.  Signed immediates outside the 32-bit range are rejected by the
validator, not the syntax.

**Known limitation**: instructions whose operand shape lies outside these
four rules — memory operands, three-operand forms, label references, shifts,
conditional jumps — cannot be expressed in the bare form.  Use Form 0 or
Form 1 for those.  As noted above, all three forms apply the same profile
restrictions, so switching forms does not expand the accepted instruction set.

## Certificates and use with the leaf checker

The macro expands through the existing `x86%` notation into ordinary
`Ext.Instr` constructors. A `Literal source` carries kernel proofs that
`Assembly.parse source` gives those exact terms, the body profile accepts
them, and `Region.decode?` consumes all of `Ext.encode`'s concatenated
bytes and recovers the same instructions. `Literal.listing` uses that
addressed decoder with origin zero. The macro's preflight supplies
diagnostics. The proof obligations make the macro and the report printer
irrelevant to the validity of the certificate. The claim is about the
repository's parser and canonical x86 model. The kernel checks the proofs
against those definitions.

`.functionObject` supplies the bytes through the existing
`PureLeaf.FunctionObject` with base and entry offset zero, a SysV profile
tag, and an empty relocation list.  All three entry points produce the same
`Literal` and therefore the same `.functionObject`.  The
[original checks](../../../Silmaril/Elf/Corpus/SqliteAssembly/Checks.lean)
and the
[multi-line checks](../../../Silmaril/Elf/Corpus/SqliteAssembly/MultiLineChecks.lean)
both pass the literal to `LeafBundle.checkRegisterBody` and compare bytes
with `SqliteLeaves.Entry.threadsafe.code`.

The literal supports only origin zero; the displayed addresses are
offsets. For execution through the existing leaf contracts, the caller
supplies the bias, a nonwrapping lower-canonical span, executable bytes
mapped at the chosen entry, and the readable return slot and return
target required by `PureLeaf.CallReady`.

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteAssembly.Checks \
           +Silmaril.Elf.Corpus.SqliteAssembly.MultiLineChecks
lake env leanchecker --verbose Silmaril.X86.Assembly.Body.Defs
lake env leanchecker --verbose Silmaril.X86.Assembly.Body.Notation
lake env leanchecker --verbose Silmaril.Elf.Corpus.SqliteAssembly.Checks
lake env leanchecker --verbose Silmaril.Elf.Corpus.SqliteAssembly.MultiLineChecks
```
