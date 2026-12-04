module

public import Silmaril.Prelude.ChoiceMonad.Concrete.Defs
import Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.Thms

/-! # The genuine nonempty-set monad laws -/

@[expose] public section

namespace Silmaril.NSet

instance : LawfulMonad NSet :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.instLawfulMonadNSet

end Silmaril.NSet
