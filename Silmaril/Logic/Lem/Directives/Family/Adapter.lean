module

public import Silmaril.Logic.Lem.Directives.Family.Check
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # An opt-in declaration check without new primitive or pattern rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family
open Elaboration (Rules Adapter)

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d pub v :=
    Nonempty (Checked t w.lookup s.visible d.val) ∧ pub = {} ∧ v = w

/-- Plan a job and inspect its preceding frame when it runs. Keep
the declaration in the history. Add no spelling, test or selector. -/
def adapter (t : Surface.Target) (D : Core.TypeModel) : Adapter (rules t) D := fun r inc => {
  plan dst _ d := match d.val with
    | .directive (.patternMatch ts ..) =>
        if dst == t && Elaboration.selected t ts then some (.ok {}) else none
    | _ => none
  installStep w hr _ s d pub _ :=
    if d.val matches .directive (.patternMatch ..) then some <|
      match check w.lookup s.visible t d.span d.val with
      | .error err => .error err
      | .ok q => if h : pub = {} then
        .ok ⟨w, .id w, r, hr, .inl (inc.rules.2.2.1 _ _ _ _ _ ⟨⟨q⟩, h, rfl⟩)⟩
        else Elaboration.reject d.span "unexpected pattern family publication"
    else none }

end Silmaril.Logic.Lem.Directives.Family
