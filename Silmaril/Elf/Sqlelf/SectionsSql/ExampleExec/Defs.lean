module

public import Silmaril.Elf.Sqlelf.SectionsSql.Claims.Defs
public import Silmaril.Elf.Parse.Defs
public import Silmaril.Project.Formats.Elf.Thms

/-! # `elf_sections` of `examples/project-formats/example-exec.elf`

The artifact is the reproducible x86-64 `ET_EXEC` that `examples/project-formats/build.sh` rebuilds
bit for bit (gcc 13.3.0, GNU ld 2.42; SHA-256 in `examples/project-formats/RECEIPTS.sha256`).
Its bytes are `Silmaril.Project.Formats.exampleExec`, the `include_bytes` of that file that the
project format `elf.exec-x86` already reads. `F` is the blob of those bytes that the ELF parse
reads.

Path policy: the `path` column holds the repository-relative path `path`, as if
`sqlelf examples/project-formats/example-exec.elf` ran from the repository root. SQLELF copies its
command-line argument into the column. Another spelling of the path gives other cells, so the
claims of `ExampleExec.Thms` are about this path.

`sqlelf-pages` checks that the file at `path` has `size` bytes, that its SHA-256 is `sha256`, and
that they equal the bytes in the environment before it exports any row.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.SectionsSql.ExampleExec

/-- The value of the `path` column, and the file's path from the repository root. -/
def path : String := "examples/project-formats/example-exec.elf"

/-- The file's SHA-256, as in `examples/project-formats/RECEIPTS.sha256`. -/
def sha256 : String := "78876f12a993ef67ba550ff2061043f506f0b03b4ecc465119cc07675fa0ec9f"

/-- The file's size in bytes. -/
def size : Nat := 632

/-- The file the ELF parse reads: the bytes `include_bytes` embeds. -/
def F : Silmaril.X86.Link.Blob := Silmaril.Elf.blobOf Silmaril.Project.Formats.exampleExec

end Silmaril.Elf.Sqlelf.SectionsSql.ExampleExec
