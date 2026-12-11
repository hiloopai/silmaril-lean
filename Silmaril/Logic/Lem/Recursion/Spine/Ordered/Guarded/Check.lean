module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Check
public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect

/-! # Check the guard outside the cons binders, in the same frozen world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded
open Core
open Elaboration (Check Scope World reject)

def handles (src : Source.Binding) : Bool := src.body.val matches .ite _ _ ⟨_, .cases (some _) _⟩

def lower (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (src : Source.Binding) : Check (Certified w s src) := do
  match eq : src.body.val with
  | .ite c z e =>
    let o ← Spine.elaborateWith w s go {src with body := e}
    let some p := args? o.split.args.length o.sig.result | reject src.body.span "incorrect guarded function arity"
    let run := fun u t =>
      (bindParameters (go o.sig.params) o.split.args.length [Source.name src] (one o.sig.result) u (some t)).bind
        (Elaboration.requireType u.span t)
    let test ← run (Elaboration.curry o.split.args c) p.test
    let yes ← run (o.split.rhs z) o.sig.result
    let sh := Directives.Inline.shift Fin.elim0 o.sig.result
    let some ⟨t, ht⟩ := Ranked.narrow sh test.term | reject c.span "recursive use before list match"
    let some ⟨a, ha⟩ := Ranked.narrow sh yes.term | reject z.span "recursive use before list match"
    let k := Rows.mk c z e eq o.toPlan p t a
    let some q := compile k.arms | reject src.body.span "cannot prove descent in guarded list match"
    let plan : Ordered.Plan w.frame s src := ⟨o.sig, o.fresh, o.elt, .guarded k, .plain o.specification⟩
    return ⟨plan, by
      simp [plan, Template.premises, k, Rows.premises]
      rintro _ (rfl | rfl | rfl | rfl) <;>
        first | exact ht.symm ▸ test.lowers | exact ha.symm ▸ yes.lowers | exact o.baseChecked | exact o.stepChecked, q⟩
  | _ => reject src.body.span "expected a guarded list match"

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded
