module

public import Silmaril.Elf.SymbolCode.Thms
public import Silmaril.Elf.SymbolCode.Examples.HelloGcc.Edges
public import Silmaril.Elf.Staged.Pinned.HelloGcc.Thms
meta import Lean.Elab.GuardMsgs
meta import Lean.Elab.Command

/-! # Consumer checks for `hello-gcc` (imported opaque root, edge constants only)

The root `myElfRaw`/`myElfFile` is opaque here (checked below with the public environment API).
Every claim uses imported edge theorems, the landed generated parse
`Silmaril.Elf.Staged.Pinned.HelloGcc.parses`, and evaluation of small metadata literals; no proof
here evaluates the root.

Keys use the actual section index of `.symtab` (28) and `.dynsym` (6).
-/

@[expose] public section

namespace Silmaril.Elf.SymbolCode.Examples.HelloGcc

open Silmaril Silmaril.Elf Silmaril.Elf.Staged.Pinned Silmaril.Elf.SymbolCode

/-- The file the ELF specification reads, over the opaque root. -/
noncomputable abbrev F : Silmaril.X86.Link.Blob := blobOf ⟨myElfRaw⟩

/-- Its parse (landed generated metadata). -/
def A : File := HelloGcc.L.assemble HelloGcc.bodies HelloGcc.ld

theorem parses : Parses F A := by
  show Parses (blobOf ⟨myElfRaw⟩) A
  rw [myElfRaw_eq]; exact Silmaril.Elf.Staged.Pinned.HelloGcc.parses

theorem profile : x86_64Pie.Matches A := by decide

/-- `main`'s declared extent (`[0x1060, 0x107b)`), from two adjacent certificate edges. -/
def mainCode : List (BitVec 8) := (main_0_bytes ++ main_1_bytes).map (·.toBitVec)

/-- **`.symtab` (section 28) entry 31 is the function `main`; its 27 declared bytes at file
offset 0x1060 are `mainCode`.** -/
theorem symtab_28_31_s_main_f_code :
    SymCode F x86_64Pie 28 31 (nameOf "main") 0x1060 mainCode :=
  symCode_of_adjacent myElfFile_toByteArray parses profile (s := HelloGcc.s28_31) rfl (by decide)
    rfl (by decide) main_0 main_1

/-! ## Axioms -/

/--
info: 'Silmaril.Elf.SymbolCode.Examples.HelloGcc.symtab_28_31_s_main_f_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symtab_28_31_s_main_f_code

/--
info: 'Silmaril.Elf.SymbolCode.symCode_of_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms symCode_of_adjacent

/-! ## Name lookup by section index (names are data, not keys) -/

example : namedIn A 28 (nameOf "main") = [31] := by decide
example : namedIn A 28 (nameOf "crtstuff.c") = [4, 12] := by decide
example : namedIn A 28 (nameOf "__libc_start_main") = [] := by decide
example : namedIn A 28 (nameOf "__libc_start_main@GLIBC_2.34") = [18] := by decide
example : namedIn A 6 (nameOf "__libc_start_main") = [1] := by decide
example : (A.versyms.bind (·[1]?)) = some 2 := by decide

/-! ## Pinned checks on real entries -/

example : (entryAt A 28 31).bind (codeOffset A) = .ok 0x1060 := rfl
example : (entryAt A 28 29).bind (codeOffset A) = .ok 0x1080 := rfl
example : (entryAt A 28 18).bind (codeOffset A) = .error .undefined := rfl
example : (entryAt A 28 4).bind (codeOffset A) = .error .notFunction := rfl
example : (entryAt A 28 27).bind (codeOffset A) = .error .notFunction := rfl
example : (entryAt A 28 5).bind (codeOffset A) = .error .zeroSize := rfl
example : (entryAt A 28 35).bind (codeOffset A) = .error .zeroSize := rfl
example : (entryAt A 28 36).bind (codeOffset A) = .error .noEntry := rfl
example : (entryAt A 16 0).bind (codeOffset A) = .error .notSymbolTable := rfl

/-! ## The root is opaque here (public environment API; no kernel internals) -/

/-- info: myElfRaw: axiom, myElfFile: axiom -/
#guard_msgs in
run_cmd do
  let env ← Lean.getEnv
  let kind (n : Lean.Name) : String := match env.find? n with
    | some (.axiomInfo _) => "axiom" | some (.defnInfo _) => "def" | some _ => "other" | none => "missing"
  Lean.logInfo m!"myElfRaw: {kind ``myElfRaw}, myElfFile: {kind ``myElfFile}"

example : myElfFile.len = 15960 := by
  fail_if_success rfl
  exact myElfFile_len

/-! ## Missing or mismatched edges do not join -/

/--
error: Application type mismatch: The argument
  main_0
has type
  Win myElfFile 4192 4200 main_0_bytes
but is expected to have type
  Win myElfFile 4219 ?m.10 ?m.12
in the application
  win_adjacent main_1 main_0
-/
#guard_msgs in
example := win_adjacent main_1 main_0

end Silmaril.Elf.SymbolCode.Examples.HelloGcc
