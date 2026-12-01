# Checked x86-64 assembly literals

Import `Silmaril.X86.Assembly.Body.Notation` and name an `x86body%` term with
an ordinary Lean definition.

```lean
import Silmaril.X86.Assembly.Body.Notation

def copyAndClear := x86body% "mov eax, edi\nxor ecx, ecx\nret"

#eval IO.println copyAndClear.report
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

The syntax rejects AT&T spelling, other operand widths, memory operands of
every size, displacements, labels, directives, relocations, and jumps or
calls (including explicit PC-relative forms). The parser reports source
line numbers. The narrower literal profile reports a one-based instruction
index, counting only instruction lines. The Lean error marks the string
literal.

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
tag, and an empty relocation list. The
[worked checks](../../Silmaril/Elf/Corpus/SqliteAssembly/Checks.lean)
offer an independently written `LeafBundle.Body .registers` to
`LeafBundle.checkRegisterBody`. They also compare the literal
`mov eax, imm32 1\nret` byte for byte with
`SqliteLeaves.Entry.threadsafe.code`. That equality is about the byte
string. The [SQLite ELF artifact checker](../../tools/sqlite-leaf-check/README.md)
supplies the separate file, symbol, placement, and relocation evidence
for pinned receipts.

The literal supports only origin zero; the displayed addresses are
offsets. For execution through the existing leaf contracts, the caller
supplies the bias, a nonwrapping lower-canonical span, executable bytes
mapped at the chosen entry, and the readable return slot and return
target required by `PureLeaf.CallReady`.

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteAssembly.Checks
lake env leanchecker --verbose Silmaril.X86.Assembly.Body.Defs
lake env leanchecker --verbose Silmaril.X86.Assembly.Body.Notation
lake env leanchecker --verbose Silmaril.Elf.Corpus.SqliteAssembly.Checks
```
