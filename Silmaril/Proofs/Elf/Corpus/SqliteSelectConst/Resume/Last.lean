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

-- Consecutive instruction fetches share the same small list of possible spans.
private def coversPage (p : Nat) (s : Image.Span) : Bool :=
  decide (s.address / 256 ≤ p ∧ p ≤ (s.address + s.width) / 256)

@[local cbv_eval] private theorem readSpans_page (spans : List Image.Span) (a : Nat) :
    readSpans spans a =
      (spans.filter (coversPage (a / 256))).findSome? (fun s => spanByte s a) := by
  unfold readSpans
  induction spans with
  | nil => rfl
  | cons s spans ih =>
    by_cases hp : coversPage (a / 256) s = true
    · simp [hp, List.findSome?_cons, ih]
    · have miss : spanByte s a = none := by
        unfold spanByte
        simp only [coversPage, decide_eq_true_eq] at hp
        rw [ite_eq_right (by omega)]
      simp [hp, miss, ih]

-- Read the instruction window in one pass when every byte is fetchable.
@[local cbv_eval] private theorem fetchWindow_batch (m : Silmaril.Process.Memory) (n a : Nat) :
    Silmaril.X86.fetchWindow m n a =
      match m.fetchBytes a n with
      | some bytes => bytes
      | none => match n, m.fetchBytes a 1 with
        | k + 1, some [byte] => byte :: Silmaril.X86.fetchWindow m k (a + 1)
        | _, _ => [] := by
  cases h : m.fetchBytes a n with
  | some bs =>
    have pref := Silmaril.X86.fetchBytes_prefix_fetchWindow h (Nat.le_refl n)
    have len := Silmaril.Process.Memory.readWith_length h
    exact (pref.eq_of_length_le (by simpa [len] using Silmaril.X86.fetchWindow_length_le m n a)).symm
  | none =>
    cases n <;> simp only [Silmaril.X86.fetchWindow]
    split <;> simp_all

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
