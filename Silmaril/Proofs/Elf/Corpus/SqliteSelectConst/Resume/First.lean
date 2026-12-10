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

private theorem first (a b : Int32) :
    rowPost b true a 3 (invoke firstPCs (twoInitial a b)) := by
  unfold rowPost Saved fields
  rw [yield_eq, cell_eq]
  cbv
  exact ⟨rfl, rfl⟩

theorem first_call (a b : Int32) :
    ∃ r, invoke firstPCs (twoInitial a b) = some r ∧
      observeCall r = yielded true a ∧ Saved b true a 3 r :=
  post_exists (first a b)

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
