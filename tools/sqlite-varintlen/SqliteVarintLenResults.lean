module

public import Silmaril.Elf.Corpus.SqliteVarintLen.Thms
public import Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen.Thms

public section

namespace SqliteVarintLenResults

open Silmaril.X86
open Silmaril.X86.PureLeaf
open Silmaril.Compile.C.Sem
open Silmaril.Compiler.C.PureSpec
open Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen (contract program checked)
open Silmaril.Elf.Corpus.SqliteVarintLen

def sourceLength (x : Word) : Nat := (contract.result [(x.toNat : Int)]).toNat

theorem source_agrees (x : Word) :
    contract.domain [(x.toNat : Int)] ∧ program.run 10 [(x.toNat : Int)] = .ok (length x : Int) ∧
      length x = sourceLength x := by
  have domain : contract.domain [(x.toNat : Int)] := by
    have fits := x.isLt
    simp [contract, Contract.domain, definedInputDomain, inputDomain, Scalar.inRange, Scalar.bytes,
      Scalar.signed, C0.inRange, fits]
  have value : contract.result [(x.toNat : Int)] = (length x : Int) := rfl
  obtain ⟨ran, _⟩ := checked _ domain
  rw [value] at ran
  exact ⟨domain, ran, by simp [sourceLength, value]⟩

theorem gcc_source : Correct gccObject gccScratch 32 sourceLength := by
  rw [show sourceLength = length from funext fun x => (source_agrees x).2.2.symm]
  exact gcc

theorem clang_source : Correct clangObject clangScratch 51 sourceLength := by
  rw [show sourceLength = length from funext fun x => (source_agrees x).2.2.symm]
  exact clang

-- Altering a shift byte breaks the original instruction listing.
private def changedShift : FunctionObject :=
  { gccObject with region :=
      { gccObject.region with bytes := gccObject.body.take 3 ++ [6] ++ gccObject.body.drop 4 } }

example : Listing.check changedShift gccCode = false := by decide

-- This rel8 still decodes with the new listing, then fails the instruction-boundary gate.
private def changedBranch : FunctionObject :=
  { gccObject with region :=
      { gccObject.region with bytes := gccObject.body.take 24 ++ [0xf8] ++ gccObject.body.drop 25 } }

private def changedCode : List Listing.Entry :=
  gccCode.take 6 ++ [⟨23, 2, ins (.jcc8 .ne 0xf8)⟩] ++ gccCode.drop 7

example : Listing.check changedBranch changedCode = true := by decide
example : Loop.check changedBranch changedCode 16 gccScratch = false := by decide
example : Loop.check changedBranch changedCode 17 gccScratch = false := by decide

example : Loop.check clangObject clangCode 32 gccScratch = false := by decide
example : Loop.check gccObject gccCode 16 [.rax, .rdi, .rsp] = false := by decide

example : (program.run 10 [-1]).isOk = false := by decide
example : (program.run 10 [2^64]).isOk = false := by decide
example : (program.run 9 [2^63]).isOk = false := by decide
example : (program.run 10 [2^56 - 1]).toOption = some 8 := by decide
example : (program.run 10 [2^56]).toOption = some 9 := by decide
example : (program.run 10 [2^63 - 1]).toOption = some 9 := by decide
example : (program.run 10 [2^63]).toOption = some 10 := by decide

#print axioms Silmaril.Elf.Corpus.SqliteVarintLen.gcc_admits
#print axioms Silmaril.Elf.Corpus.SqliteVarintLen.clang_admits
#print axioms Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen.checked
#print axioms Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen.ten_iff
#print axioms Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen.ninth_byte
#print axioms SqliteVarintLenResults.source_agrees
#print axioms SqliteVarintLenResults.gcc_source
#print axioms SqliteVarintLenResults.clang_source

end SqliteVarintLenResults
