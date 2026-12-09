module

public import Silmaril.Formats.Parser.Event.Incremental.Thms
public import Silmaril.Semantics.Tokens.Defs

/-!
# Committed output as a streaming transducer

The transducer carries feed errors in its state. Its flush has no verdict
channel. In particular, tokenization alone cannot certify success at EOF.
-/

@[expose] public section

namespace Silmaril.Formats.Parser.Event.Machine

universe u v w x
variable {S : Type u} {I : Type v} {O : Type w} {Err : Type x} (m : Machine S I O Err)

def toTransducer : Streams.Transducer (Except Err S) I O where
  init := .ok m.init
  step s i := m.feed s [i]
  flush s := (m.complete (s, [])).2

theorem toTransducer_run (s : Except Err S) (xs : List I) :
    m.toTransducer.run s xs = m.feed s xs := by
  induction xs generalizing s with
  | nil => simp [Streams.Transducer.run]
  | cons i is ih => rw [Streams.Transducer.run, ih]; exact (m.feed_append s [i] is).symm

theorem toTransducer_tokenize (xs : List I) :
    m.toTransducer.tokenize xs = (m.run xs).2 := by
  rw [Streams.Transducer.tokenize, Streams.Transducer.emitted, Streams.Transducer.state, toTransducer_run]
  cases h : m.feed (.ok m.init) xs with
  | mk status out => cases status <;> simp [run, toTransducer, h, complete]

end Silmaril.Formats.Parser.Event.Machine
