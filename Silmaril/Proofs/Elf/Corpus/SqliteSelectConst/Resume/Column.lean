module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Evaluation

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Process.Mt.X86 (XCfg)
open Silmaril.Process.Mt (le)
open Silmaril.X86 (Word)

set_option maxHeartbeats 30000000
set_option maxRecDepth 120000
set_option cbv.maxSteps 24000000

private theorem column_eq (k : Int32) :
    (expectedQuery k).2.1 =
      { (expectedQuery k).2.1 with
        rowValue := some (unpack (le 8 k.toInt64.toBitVec))
        result := some (copyDword (copyDword (copyDword (x86Word ((le 8 k.toInt64.toBitVec).take 4))))) } := by
  simp [expectedQuery, Observation.expected, copyDword, x86Word_eq_unpack, take_mt_le, unpack_le,
    Int32.toInt64, Int64.toBitVec, low_sign_extend]

private theorem column (b k : Int32) (steps : Word) (c : XCfg Unit) (h : Saved b false k steps c) :
    post (fun d => observeCall d = (expectedQuery k).2.1 ∧ Saved b false k steps d)
      (runCall false .columnInt0 c) := by
  rw [column_eq]
  rw [saved_eq h]
  cbv
  exact ⟨rfl, rfl⟩

theorem column_call {b k : Int32} {steps : Word} {c : XCfg Unit} (h : Saved b false k steps c) :
    ∃ d, runCall false .columnInt0 c = some d ∧
      observeCall d = (expectedQuery k).2.1 ∧ Saved b false k steps d :=
  post_exists (column b k steps c h)

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
