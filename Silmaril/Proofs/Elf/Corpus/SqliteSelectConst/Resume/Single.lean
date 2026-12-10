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

private theorem single (k : Int32) :
    rowPost k false k 4 (invoke Image.stepRowPCs (initial false k)) := by
  unfold rowPost Saved fields
  rw [yield_eq, cell_eq]
  cbv
  exact ⟨rfl, rfl⟩

theorem single_call (k : Int32) :
    ∃ r, invoke Image.stepRowPCs (initial false k) = some r ∧
      observeCall r = yielded false k ∧ Saved k false k 4 r :=
  post_exists (single k)

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
