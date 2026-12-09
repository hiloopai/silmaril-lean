module

public import Silmaril.Semantics.MaurerUB.Sink.Defs
import Silmaril.Proofs.Semantics.MaurerUB.Sink

/-! The successful-path category is the full subcategory on ordinary states. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

open CategoryTheory
universe u

namespace Sink

variable {A B X Y : Type u} (m : MaurerWP.Model A X)

theorem run (w : List A) (s : Option X) :
    MaurerMachine.Word.run (step m) w s = s.bind (MaurerWP.run m w) :=
  Proofs.Semantics.MaurerUB.sink_run m w s

@[simp] theorem run_some (w : List A) (s : X) :
    MaurerMachine.Word.run (step m) w (some s) = MaurerWP.run m w s := run m w (some s)

@[simp] theorem run_none (w : List A) :
    MaurerMachine.Word.run (step m) w none = none := run m w none

def embed : Word.Obj m ⥤ Obj m where
  obj := some
  map p := ⟨p.word, (run_some m _ _).trans p.arrives⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def fullyFaithful : (embed m).FullyFaithful where
  preimage p := ⟨p.word, (run_some m _ _).symm.trans p.arrives⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (embed m).Full := (fullyFaithful m).full
instance : (embed m).Faithful := (fullyFaithful m).faithful

/-- On morphisms both routes retain the same relabelled word. -/
theorem naturality (n : MaurerWP.Model B Y) (f : X → Y) (g : A → B)
    (h : ∀ a s, (m a s).map f = n (g a) (f s)) :
    Word.functor m n f g h ⋙ embed n = embed m ⋙ functor m n f g h := rfl

end Sink

theorem Machine.sink_interpret (H : Machine.{u}) :
    H.interpret ⋙ Sink.embed H.computer.step = Sink.embed H.step ⋙ H.interpretSink := rfl

/-- At the sink even an everywhere-undefined operation gives a loop. -/
theorem Machine.interpretSink_full_iff (H : Machine.{u}) :
    H.interpretSink.Full ↔ Function.Surjective H.op :=
  Proofs.Semantics.MaurerUB.sink_full H

theorem Machine.interpretSink_faithful_iff (H : Machine.{u}) :
    H.interpretSink.Faithful ↔ Function.Injective H.op :=
  Proofs.Semantics.MaurerUB.sink_faithful H

end Silmaril.Semantics.MaurerUB
