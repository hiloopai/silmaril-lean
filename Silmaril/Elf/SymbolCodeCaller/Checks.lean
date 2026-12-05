module

public import Silmaril.Elf.SymbolCode.Thms
public import Silmaril.Elf.SymbolCode.Examples.HelloGcc.Edges
public import Silmaril.Elf.SymbolCode.Examples.HelloGcc.Checks
public import Silmaril.Elf.SymbolCodeCaller.HelloClangEdges
public import Silmaril.Elf.Staged.Pinned.HelloClang.Thms
meta import Lean.Elab.GuardMsgs
meta import Lean.Elab.Command

/-! # Independent caller-side checks for `Silmaril.Elf.SymbolCode`

Exercises the actual v1 `Silmaril.Elf.SymbolCode` API (PR #6909) from an external consumer leaf:

1. Direct consumption of explicitly imported adjacent window edges (`HelloGcc.main_0`,
   `HelloGcc.main_1`) through `symCode_of_adjacent`, `win_adjacent`, `win_length`, and
   `readLE_of_win` — with no registry and no root unfolding.
2. Simultaneous `.olean` import of two opaque roots sharing the same short local names
   (`myElfRaw`, `myElfFile`, `main_0`, `main_1`) in distinct namespaces (`Examples.HelloGcc` vs.
   `SymbolCodeCaller.HelloClang`), verifying distinct qualified Lean `Name`s, opaque `axiom`
   visibility, and distinct certified `main` extents.
3. Exact `mem_namedIn` agreement, raw `st_name` vs. `.gnu.version` index preservation, and
   coverage of every `Reject` constructor exposed by `entryAt` and `codeOffset`.
4. Ambient `simp` hygiene (no global `@[simp]` rewriting on imported root/window terms) and
   type-level rejection of cross-root edge joins.
5. Standard axioms only (`#print axioms`).

Exact bytes only: nothing here claims x86-64 disassembly, CFG reachability, ABI compliance, or
function semantics. No input binary is ever executed.
-/

@[expose] public section

namespace Silmaril.Elf.SymbolCodeCaller

open Silmaril Silmaril.Elf Silmaril.Elf.SymbolCode

/-! ## 1. Independent consumption of `HelloGcc` imported edges -/

/-- Re-derive `HelloGcc`'s `main` `SymCode` independently from the exported adjacent edges. -/
theorem gcc_main_from_imported_edges :
    SymCode Examples.HelloGcc.F x86_64Pie 28 31 (nameOf "main") 0x1060
      Examples.HelloGcc.mainCode :=
  symCode_of_adjacent Examples.HelloGcc.myElfFile_toByteArray Examples.HelloGcc.parses
    Examples.HelloGcc.profile (s := Silmaril.Elf.Staged.Pinned.HelloGcc.s28_31) rfl (by decide)
    rfl (by decide) Examples.HelloGcc.main_0 Examples.HelloGcc.main_1

/-- Combined window gives exact length (27) and little-endian value without unfolding the root. -/
theorem gcc_main_window_join :
    Win Examples.HelloGcc.myElfFile 0x1060 0x107b
      (Examples.HelloGcc.main_0_bytes ++ Examples.HelloGcc.main_1_bytes) :=
  win_adjacent Examples.HelloGcc.main_0 Examples.HelloGcc.main_1

theorem gcc_main_window_length :
    (Examples.HelloGcc.main_0_bytes ++ Examples.HelloGcc.main_1_bytes).length = 27 :=
  win_length gcc_main_window_join

theorem gcc_main_readLE :
    Examples.HelloGcc.myElfFile.readLE 0x1060 (0x107b - 0x1060) =
      some (KBytes.leVal (Examples.HelloGcc.main_0_bytes ++ Examples.HelloGcc.main_1_bytes)) :=
  readLE_of_win gcc_main_window_join

/-- Both `HelloGcc` and `HelloClang` `main` extents lie inside one physical 4 KiB leaf
(`0x1000`–`0x1fff`); neither is a physical leaf crossing. -/
theorem both_main_extents_within_leaf_1 :
    0x1060 / 4096 = 1 ∧ (0x107b - 1) / 4096 = 1 ∧
    0x1140 / 4096 = 1 ∧ (0x1151 - 1) / 4096 = 1 := by
  decide

/-! ## 2. Second pinned fixture (`HelloClang`) and same-name / different-root isolation -/

noncomputable abbrev clangF : Silmaril.X86.Link.Blob := blobOf ⟨HelloClang.myElfRaw⟩

def clangA : File :=
  Silmaril.Elf.Staged.Pinned.HelloClang.L.assemble
    Silmaril.Elf.Staged.Pinned.HelloClang.bodies
    Silmaril.Elf.Staged.Pinned.HelloClang.ld

theorem clangParses : Parses clangF clangA := by
  show Parses (blobOf ⟨HelloClang.myElfRaw⟩) clangA
  rw [HelloClang.myElfRaw_eq]; exact Silmaril.Elf.Staged.Pinned.HelloClang.parses

theorem clangProfile : x86_64Pie.Matches clangA := by decide

def clangMainCode : List (BitVec 8) :=
  (HelloClang.main_0_bytes ++ HelloClang.main_1_bytes).map (·.toBitVec)

/-- `.symtab` (section 28) entry 31 of `hello-clang` is `main`: 17 declared bytes at `0x1140`. -/
theorem clang_symtab_28_31_s_main_f_code :
    SymCode clangF x86_64Pie 28 31 (nameOf "main") 0x1140 clangMainCode :=
  symCode_of_adjacent HelloClang.myElfFile_toByteArray clangParses clangProfile
    (s := Silmaril.Elf.Staged.Pinned.HelloClang.s28_31) rfl (by decide) rfl (by decide)
    HelloClang.main_0 HelloClang.main_1

-- Both roots are opaque `axiom`s here and carry distinct qualified Lean `Name`s.
/--
info: gccRaw=axiom, gccFile=axiom, clangRaw=axiom, clangFile=axiom, distinctNames=true
-/
#guard_msgs in
run_cmd do
  let env ← Lean.getEnv
  let kind (n : Lean.Name) : String := match env.find? n with
    | some (.axiomInfo _) => "axiom" | some (.defnInfo _) => "def" | some _ => "other" | none => "missing"
  let distinct := (``Examples.HelloGcc.myElfFile != ``HelloClang.myElfFile) &&
    (``Examples.HelloGcc.myElfRaw != ``HelloClang.myElfRaw)
  Lean.logInfo m!"gccRaw={kind ``Examples.HelloGcc.myElfRaw}, gccFile={kind ``Examples.HelloGcc.myElfFile}, clangRaw={kind ``HelloClang.myElfRaw}, clangFile={kind ``HelloClang.myElfFile}, distinctNames={distinct}"

/-- Distinct binaries yield distinct lengths and distinct certified `main` code bytes. -/
theorem gcc_clang_distinct_extents :
    Examples.HelloGcc.myElfFile.len ≠ HelloClang.myElfFile.len ∧
      Examples.HelloGcc.mainCode ≠ clangMainCode := by
  refine ⟨?_, by decide⟩
  rw [Examples.HelloGcc.myElfFile_len, HelloClang.myElfFile_len]
  decide

example : HelloClang.myElfFile.len = 16008 := by
  fail_if_success rfl
  exact HelloClang.myElfFile_len

/-! ## 3. Ambient `simp` hygiene (no global `@[simp]` pollution) -/

/-- error: `simp` made no progress -/
#guard_msgs in
example : Examples.HelloGcc.myElfFile.len = 15960 := by simp

/-- error: `simp` made no progress -/
#guard_msgs in
example : Win Examples.HelloGcc.myElfFile 0x1060 0x1068 Examples.HelloGcc.main_0_bytes := by simp

/-! ## 4. Exact `mem_namedIn`, raw names vs. `.gnu.version` index, and `Reject` coverage -/

theorem gcc_main_in_namedIn : 31 ∈ namedIn Examples.HelloGcc.A 28 (nameOf "main") :=
  mem_namedIn.mpr ⟨Silmaril.Elf.Staged.Pinned.HelloGcc.s28_31, rfl, by decide⟩

theorem clang_main_in_namedIn : 31 ∈ namedIn clangA 28 (nameOf "main") :=
  mem_namedIn.mpr ⟨Silmaril.Elf.Staged.Pinned.HelloClang.s28_31, rfl, by decide⟩

-- Raw `st_name` is preserved verbatim without stripping `@GLIBC_2.2.5`; `.dynsym` keeps
-- the `.gnu.version` index separately (`versyms[3] = 3` for `puts` in section 6).
example : namedIn clangA 28 (nameOf "crtstuff.c") = [3, 12] := by decide
example : namedIn clangA 28 (nameOf "puts") = [] := by decide
example : namedIn clangA 28 (nameOf "puts@GLIBC_2.2.5") = [21] := by decide
example : namedIn clangA 6 (nameOf "puts") = [3] := by decide
example : (clangA.versyms.bind (·[3]?)) = some 3 := by decide

-- Synthetic minimal metadata checks covering the `Reject` constructors not present in `hello-gcc`.
private def mkFuncSym (shndx value size : Nat) : Silmaril.Formats.ELF.ObjectSymbol :=
  ⟨⟨0, 18, 0, shndx, value, size⟩, nameOf "f"⟩

private def relocFile : File :=
  { Examples.HelloGcc.A with header := { Examples.HelloGcc.A.header with fileType := ET_REL } }

example : codeOffset relocFile (mkFuncSym 16 0x1060 4) = .error .relocatable := rfl
example : codeOffset Examples.HelloGcc.A (mkFuncSym 0xfff1 0x1060 4) = .error (.special 0xfff1) := rfl
example : codeOffset Examples.HelloGcc.A (mkFuncSym 99 0x1060 4) = .error .noSection := rfl
example : codeOffset Examples.HelloGcc.A (mkFuncSym 26 0x4010 4) = .error .notProgbits := rfl
example : codeOffset Examples.HelloGcc.A (mkFuncSym 18 0x2000 4) = .error .notAllocExec := rfl
example : codeOffset Examples.HelloGcc.A (mkFuncSym 16 0x1060 999) = .error .outOfSection := rfl

-- `codeOffset` alone rejects `ET_REL`; restricting `e_type` to `ET_DYN`/`.pie` is enforced
-- by `Profile.Matches` inside `SymCode` (checked here on synthetic `ET_CORE = 4`).
private def coreFile : File :=
  { Examples.HelloGcc.A with header := { Examples.HelloGcc.A.header with fileType := 4 } }

example : ¬ x86_64Pie.Matches coreFile := by decide

/-! ## 5. Cross-root edge joins are rejected by type -/

/--
error: Application type mismatch: The argument
  HelloClang.main_1
has type
  Win HelloClang.myElfFile 4424 4433 HelloClang.main_1_bytes
but is expected to have type
  Win Examples.HelloGcc.myElfFile 4200 ?m.10 ?m.12
in the application
  win_adjacent Examples.HelloGcc.main_0 HelloClang.main_1

Note: The following definitions were not unfolded because their definition is not exposed:
  Examples.HelloGcc.myElfFile ↦ 1
  HelloClang.myElfFile ↦ 1
-/
#guard_msgs in
example := win_adjacent Examples.HelloGcc.main_0 HelloClang.main_1

/-! ## 6. Axiom audit -/

/--
info: 'Silmaril.Elf.SymbolCodeCaller.gcc_main_from_imported_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gcc_main_from_imported_edges

/--
info: 'Silmaril.Elf.SymbolCodeCaller.clang_symtab_28_31_s_main_f_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms clang_symtab_28_31_s_main_f_code

/--
info: 'Silmaril.Elf.SymbolCodeCaller.gcc_main_window_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gcc_main_window_join

end Silmaril.Elf.SymbolCodeCaller
