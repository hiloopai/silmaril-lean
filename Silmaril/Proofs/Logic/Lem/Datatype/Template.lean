module

public import Silmaril.Logic.Lem.Datatype.Template.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Template.Proofs
open Core

theorem denote_eq {n l : Nat} {old : List TypeCtor} {I J : TypeModel} (e : Agrees old I J)
    (ν : Sizes l) (δ : TyEnv n) (t : Template n l) (safe : t.Uses old) :
    @Ty.denote _ I δ (t.type ν) = @Ty.denote _ J δ (t.type ν) := by
  induction t with
  | param _ | bool | nat => rfl
  | list _ ih => exact congrArg listCarrier (ih safe)
  | prod _ _ ha hb | arr _ _ ha hb => simp only [type, Ty.denote, ha safe.1, hb safe.2]
  | named c _ ts ih =>
    simp only [type, Ty.specialize, Ty.denote, e c safe.1]
    exact congrArg _ (funext fun i => ih i (safe.2 i))

end Silmaril.Logic.Lem.Datatype.Template.Proofs
