module

public import Silmaril.Semantics.MaurerUB.Recovery.Defs

public section

namespace Silmaril.Proofs.Semantics.MaurerUB

open Silmaril.Semantics Silmaril.Semantics.MaurerUB
universe u

theorem recover_ops (C : MaurerMachine.Computer.{u}) :
    ((Computer.total C).recover (Computer.total_defined C)).O = C.O :=
  Set.ext fun _ => ⟨fun ⟨o, e⟩ => e ▸ o.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- Changing only the presentation of the operation set transports the
interpretation by reusing the same function at every name. -/
private def transport (H : MaurerMachine.Machine.{u}) (O : Set (H.State → H.State))
    (h : H.computer.O ⊆ O) : MaurerMachine.Machine.{u} :=
  { H with
    computer := { H.computer with O := O }
    interp := fun a => (⟨(H.op a).val, h (H.op a).property⟩, H.cell a) }

private theorem transport_eq (H : MaurerMachine.Machine.{u}) (O : Set (H.State → H.State))
    (h : O = H.computer.O) : transport H O h.ge = H := by
  subst O
  rfl

theorem recover_machine (H : MaurerMachine.Machine.{u}) :
    (Machine.total H).recover (Computer.total_defined H.computer) = H :=
  transport_eq H _ (recover_ops H.computer)

end Silmaril.Proofs.Semantics.MaurerUB
