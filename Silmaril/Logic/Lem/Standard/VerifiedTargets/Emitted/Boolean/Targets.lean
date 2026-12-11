module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Defs
public import Silmaril.Logic.HOL4.Connectives

/-! # Interpretation of the Boolean kernel constants -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean

open Library.Boolean HOL4.FromLem
variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {Γ : List (HOL4.Ty O 0)}

/-- Boolean operators expressed using the equality fragment of HOL4. -/
def binary (b : Binary) (x y : HOL4.Term S Γ .bool) : HOL4.Term S Γ .bool :=
  match b with
  | .conj => x.conj y
  | .disj => (x.eq (.bool false)).implies y
  | .imp => x.implies y
  | .equiv => x.eq y
  | .xor => (x.eq y).eq (.bool false)

def globals (B : HOL4.FromLem.Library O) : Globals B fragment S 0
  | _, ⟨_, .op .neg, _⟩ => .lam .bool (.eq (.var .here) (.bool false))
  | _, ⟨_, .op (.bin b), _⟩ => .lam .bool (.lam .bool (binary b (.var (.there .here)) (.var .here)))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean
