module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Evaluation

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Process.Mt.X86 (XCfg)

set_option maxHeartbeats 30000000
set_option maxRecDepth 120000
set_option cbv.maxSteps 24000000

private theorem next (b k : Int32) (c : XCfg Unit) (h : Saved b true k 3 c) :
    rowPost b false b 6 (invoke nextPCs c) := by
  unfold rowPost Saved fields
  rw [yield_eq, cell_eq]
  rw [saved_eq h]
  cbv
  exact ⟨rfl, rfl⟩

theorem next_call {b k : Int32} {c : XCfg Unit} (h : Saved b true k 3 c) :
    ∃ r, invoke nextPCs c = some r ∧ observeCall r = yielded false b ∧ Saved b false b 6 r :=
  post_exists (next b k c h)

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
