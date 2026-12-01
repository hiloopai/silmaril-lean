module

public import Silmaril.Machine.DriverBag.Defs
import Silmaril.Proofs.Machine.DriverBag.Sound

@[expose] public section

namespace Silmaril.Machine.DriverBag

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Exports Imports : Signature.{0, 0}} {State Other View World Event Private A : Type}

theorem Program.Total.hasReturn {env : Behavior Imports World Event} {p : Program Imports A}
    {w : World} (h : p.Total env w) : ∃ log a final, p.Runs env w log a final :=
  Proofs.hasReturn h

/-- Discharge the open program's obligations using any provider satisfying
the local import contracts, even when the provider uses a different state view. -/
theorem Program.Safe.sound {env : Behavior Imports World Event} {spec : Contract Imports View Event}
    {rep : World → View → Prop} (provider : spec.Correct env rep) {p : Program Imports A} {v post}
    (safe : p.Safe spec v post) {w} (related : rep w v) :
    p.Total env w ∧
      ∀ {log a final}, p.Runs env w log a final → ∃ v', post log a v' ∧ rep final v' :=
  Proofs.sound provider safe related

def ProgramBag.behavior (bag : ProgramBag Exports Imports Private) (env : Behavior Imports World Event) :
    Behavior Exports (Private × World) Event where
  returns := bag.Returns env
  total q s := Program.Total env (bag.body q s.1) s.2
  hasReturn h :=
    let ⟨log, (a, local'), world', run⟩ := h.hasReturn
    ⟨log, a, (local', world'), run⟩

theorem Refines.trans {Deep : Type} {low : Behavior Exports State Event}
    {mid : Behavior Exports Other Event} {high : Behavior Exports Deep Event}
    {r : State → Other → Prop} {s : Other → Deep → Prop}
    (h₁ : Refines low mid r) (h₂ : Refines mid high s) :
    Refines low high (fun x z => ∃ y, r x y ∧ s y z) :=
  Proofs.refines_trans h₁ h₂

theorem Contract.Correct.of_refines {spec : Contract Exports View Event}
    {impl : Behavior Exports State Event} {model : Behavior Exports Other Event}
    {r : State → Other → Prop} {s : Other → View → Prop}
    (correct : spec.Correct model s) (refines : Refines impl model r) :
    spec.Correct impl (fun x v => ∃ y, r x y ∧ s y v) :=
  Proofs.correct_of_refines correct refines

end Silmaril.Machine.DriverBag
