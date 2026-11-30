module

public import Silmaril.Elf.Corpus.SqliteLeaves.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteLeaves.Run

public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.X86 (Word MState)
open Silmaril.X86.Ext (Loaded Returns)

/-- Execution of the selected byte template from entry through its first return. -/
theorem template_returns (e : Entry) {exit base : Word} {m : MState}
    (loaded : Loaded m.memory base e.code) (rip : m.core.rip = base)
    (call : CallReady m exit) : Returns exit m (e.final m exit) :=
  template_sound e loaded rip call

/-- A checked function object has the exact effects of its selected contract. -/
theorem function_returns {f : FunctionObject} {request : RuleRequest} {e : Entry}
    {bias exit : Word} {m : MState} (accepted : check f request = some e)
    (loaded : Loaded m.memory (f.entry bias) f.body)
    (rip : m.core.rip = f.entry bias) (call : CallReady m exit) :
    Returns exit m (e.final m exit) :=
  check_sound accepted loaded rip call

/-- Decode the entire rounding span and validate its projected bitvector expression. -/
theorem roundup_lift {f : FunctionObject}
    (accepted : check f Entry.memRoundup.request = some .memRoundup) :
    liftRoundup f = some ⟨7, 0xfffffff8⟩ := by
  unfold liftRoundup
  rw [check_body accepted]
  decide +kernel

/-- Symbolic bit normalization checks the projected expression for every input. -/
theorem roundup_normalizes (x : BitVec 32) :
    (RoundupExpr.mk 7 0xfffffff8).eval x = roundup8 x :=
  normalize_roundup x

/-- For nonnegative signed sizes through INT_MAX - 7 inclusive, the returned
signed value is the least multiple of eight at or above the requested size. -/
theorem roundup8_toInt (x : BitVec 32) (h : x.toNat ≤ 2147483640) :
    (roundup8 x).toInt = (8 * ((x.toNat + 7) / 8) : Nat) :=
  signed_roundup x h

end Silmaril.Elf.Corpus.SqliteLeaves
