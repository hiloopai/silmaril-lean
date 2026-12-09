module

public import Silmaril.Semantics.MaurerUB.Sink.Defs

public section

namespace Silmaril.Proofs.Semantics.MaurerUB

open Silmaril.Semantics
universe u

theorem sink_run {A X : Type u} (m : MaurerWP.Model A X) (w : List A) (s : Option X) :
    MaurerMachine.Word.run (MaurerUB.Sink.step m) w s = s.bind (MaurerWP.run m w) := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons a w ih =>
    change MaurerMachine.Word.run _ w (s.bind (m a)) = _
    rw [ih]
    cases s <;> rfl

end Silmaril.Proofs.Semantics.MaurerUB
