module

public import Silmaril.Semantics.MaurerUB.Category.Defs

/-! An alternative execution category in which even a failing word has an
endpoint. The extra object lives outside the admissible memory states. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

open CategoryTheory
universe u

namespace Sink

variable {A B X Y : Type u} (m : MaurerWP.Model A X)

def step (a : A) (x : Option X) : Option X := x.bind (m a)

abbrev Obj := MaurerMachine.Word.Obj (step m)

/-- Strict transport fixes the UB object. -/
def functor (n : MaurerWP.Model B Y) (f : X → Y) (g : A → B)
    (h : ∀ a s, (m a s).map f = n (g a) (f s)) : Obj m ⥤ Obj n :=
  MaurerMachine.Word.functor _ _ (Option.map f) g (fun a x => by
    cases x with
    | none => rfl
    | some s => exact h a s)

end Sink

abbrev Computer.SinkObj (C : Computer.{u}) := Sink.Obj C.step
abbrev Machine.SinkObj (H : Machine.{u}) := Sink.Obj H.step

def Machine.interpretSink (H : Machine.{u}) : H.SinkObj ⥤ H.computer.SinkObj :=
  MaurerMachine.Word.functor _ _ id H.op (fun _ _ => rfl)

end Silmaril.Semantics.MaurerUB
