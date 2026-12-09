module

public import Silmaril.Semantics.MaurerUB.Defs

/-! Return to the extensional total model when every operation is defined
at every admissible state. Equal functions necessarily coalesce. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

universe u

namespace Computer

variable (C : Computer.{u})

def Defined : Prop := ∀ o s, (C.step o s).isSome

def eval (h : C.Defined) (o : C.Op) (s : C.State) : C.State :=
  (C.step o s).get (h o s)

def recover (h : C.Defined) : MaurerMachine.Computer.{u} where
  M := C.M
  B := C.B
  S := C.S
  O := Set.range (C.eval h)
  base_nontrivial := C.base_nontrivial
  splice := C.splice
  finiteDiff := C.finiteDiff

def recoverOp (h : C.Defined) (o : C.Op) : (C.recover h).Op :=
  ⟨C.eval h o, o, rfl⟩

theorem total_defined (T : MaurerMachine.Computer.{u}) : (total T).Defined := fun _ _ => rfl

end Computer

def Machine.recover (H : Machine.{u}) (h : H.computer.Defined) : MaurerMachine.Machine.{u} where
  computer := H.computer.recover h
  memory_nonempty := H.memory_nonempty
  A := H.A
  interp a := (H.computer.recoverOp h (H.op a), H.cell a)
  encode := H.encode
  encode_injective := H.encode_injective
  reply_valid := H.reply_valid

end Silmaril.Semantics.MaurerUB
