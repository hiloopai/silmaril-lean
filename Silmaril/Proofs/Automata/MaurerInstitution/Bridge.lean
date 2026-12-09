module

public import Silmaril.Automata.MaurerInstitution.Bridge.Defs

public section

namespace Silmaril.Proofs.Automata.MaurerInstitution

open Silmaril.Automata.MaurerInstitution Silmaril.Semantics

theorem partialMachine_replies (H : MaurerUB.Machine) (w : List H.A) (s : H.State) :
    ((partialMachine H).run w s).map Prod.snd = H.replies w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [Model.run, MaurerUB.Machine.replies]
    cases e : H.step a s <;> simp [partialMachine, e, ← ih, Option.map_map, Function.comp_def]

end Silmaril.Proofs.Automata.MaurerInstitution
