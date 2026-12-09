module

public import Silmaril.Logic.ACL2.Translated.BStar.Upstream.Source
public import Silmaril.Logic.ACL2.Translated.BStar.Thms

@[expose] public section

/-!
ACL2 8.7's own translations of three tiny `b*` definitions agree with the fragment's meaning
of the submitted `b*` forms, for every signature, interpretation and named environment, and
therefore with the fragment's elaboration. This covers simple binders, a `(when test)` early
return in both outcomes, and sequential shadowing. It is evidence for these definitions only.
-/

namespace Silmaril.Logic.ACL2.Translated.BStar.Upstream

open Standard Source

variable {S : Signature} (M : Interpretation S) (env : Name → Object)

theorem bind_agrees :
    (lower S bindFormals bindBody).map (·.eval M (named env bindFormals)) =
      eval? M bindFormals env bindForm.binders bindForm.body := rfl

theorem whenReturn_agrees :
    (lower S whenReturnFormals whenReturnBody).map (·.eval M (named env whenReturnFormals)) =
      eval? M whenReturnFormals env whenReturnForm.binders whenReturnForm.body := rfl

theorem shadow_agrees :
    (lower S shadowFormals shadowBody).map (·.eval M (named env shadowFormals)) =
      eval? M shadowFormals env shadowForm.binders shadowForm.body := rfl

/-- The ACL2 translation and the fragment's elaboration evaluate identically. -/
theorem bind_elaborate :
    (lower S bindFormals bindBody).map (·.eval M (named env bindFormals)) =
      (lower S bindFormals (bindForm.elaborate bindFormals)).map (·.eval M (named env bindFormals)) :=
  (bind_agrees M env).trans (elaborate_eval M _ _ _ env (by decide)).symm

theorem whenReturn_elaborate :
    (lower S whenReturnFormals whenReturnBody).map (·.eval M (named env whenReturnFormals)) =
      (lower S whenReturnFormals (whenReturnForm.elaborate whenReturnFormals)).map
        (·.eval M (named env whenReturnFormals)) :=
  (whenReturn_agrees M env).trans (elaborate_eval M _ _ _ env (by decide)).symm

theorem shadow_elaborate :
    (lower S shadowFormals shadowBody).map (·.eval M (named env shadowFormals)) =
      (lower S shadowFormals (shadowForm.elaborate shadowFormals)).map
        (·.eval M (named env shadowFormals)) :=
  (shadow_agrees M env).trans (elaborate_eval M _ _ _ env (by decide)).symm

end Silmaril.Logic.ACL2.Translated.BStar.Upstream
