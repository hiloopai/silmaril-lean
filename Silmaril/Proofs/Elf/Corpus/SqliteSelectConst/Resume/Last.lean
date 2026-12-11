module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Evaluation

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Process.Mt.X86 (XCfg)
open Silmaril.X86 (Word)

set_option maxHeartbeats 30000000
set_option maxRecDepth 120000
set_option cbv.maxSteps 24000000

private theorem last (b k : Int32) (steps : Word) (c : XCfg Unit) (h : Saved b false k steps c) :
    donePost k (invoke Image.stepDonePCs c) := by
  unfold donePost
  rw [done_eq]
  rw [saved_eq h]
  cbv

theorem last_call {b k : Int32} {steps : Word} {c : XCfg Unit} (h : Saved b false k steps c) :
    ∃ d, invoke Image.stepDonePCs c = some d ∧ observeCall d = Observation.expected k 101 3 0 :=
  post_exists (last b k steps c h)

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
