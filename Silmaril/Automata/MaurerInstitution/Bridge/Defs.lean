module

public import Silmaril.Automata.MaurerInstitution.Thms
public import Silmaril.Semantics.MaurerUB.Thms

/-! Maurer models name each state and each unary predicate by itself.
Use a reduct for a smaller, symbolic interface. -/

@[expose] public section

namespace Silmaril.Automata.MaurerInstitution

open CategoryTheory Silmaril.Semantics

abbrev sigOf (S L : Type) : Sig := ⟨Inst.sigOf S L, S → Prop⟩

abbrev partialComputer (C : MaurerUB.Computer) : Model Unit (sigOf C.State C.Op) :=
  ⟨C.State, id, id, C.step, fun _ _ => ()⟩

noncomputable abbrev partialMachine (H : MaurerUB.Machine) : Model Bool (sigOf H.State H.A) :=
  ⟨H.State, id, id, H.step, H.read⟩

abbrev computer (C : MaurerMachine.Computer) : Model Unit (sigOf C.State C.Op) :=
  ⟨C.State, id, id, MaurerWP.total C.step, fun _ _ => ()⟩

noncomputable abbrev machine (H : MaurerMachine.Machine) : Model Bool (sigOf H.State H.A) :=
  ⟨H.State, id, id, MaurerWP.total H.step, (MaurerUB.Machine.total H).read⟩

/-- Interpret actions by operations. Aliases are allowed. -/
def interpret (H : MaurerUB.Machine) : sigOf H.State H.A ⟶ sigOf H.State H.computer.Op :=
  ⟨⟨id, H.op⟩, id⟩

end Silmaril.Automata.MaurerInstitution
