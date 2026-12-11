module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Null.Defs
import Silmaril.Logic.Lem.ToIsabelle.Basic.Thms
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Null.Proofs
open Core
open scoped Shallow

theorem found : finalWorld.lookup ["List", "null"] = some ⟨_, original.symbol⟩ :=
  (congrArg finalWorld.lookup (show ["List", "null"] = original.key by lem_rfl)).trans original.found

theorem ordinary (δ : TyEnv 1) (l : List (δ 0).carrier) :
    finalWorld.runtime _ original.symbol δ l = l.isEmpty := by
  cases l <;> lem_rfl

theorem test (δ : TyEnv 1) (l : List (δ 0).carrier) :
    @Term.value _ finalWorld.types _ _ finalWorld.runtime replacement.term δ l = true ↔ l = [] := by
  have eq : @Term.value _ finalWorld.types _ _ finalWorld.runtime replacement.term δ l =
      (lem_at% ToIsabelle.Basic.Example.eqRef [listCarrier (δ 0)]) l [] := by lem_rfl
  rw [eq]
  exact ToIsabelle.Basic.Example.eqRef_iff (listCarrier (δ 0)) l []

end Silmaril.Logic.Lem.Library.Lists.Inline.Null.Proofs
