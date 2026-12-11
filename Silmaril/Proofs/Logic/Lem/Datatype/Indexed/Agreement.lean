module

public import Silmaril.Logic.Lem.Datatype.Indexed.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Proofs
open Core
variable {H : Header} {heads : H.Index → TypeCtor} {I J : TypeModel}
  (same : Agrees H.old I J) {s : Field H}

include same in
theorem context_eq {p : TypeCtor} (a : Label heads p s) (q : Instance p) :
    a.context I q = a.context J q := by
  induction a with
  | atom t => exact Template.denote_eq same _ _ t.1 t.2
  | child i ws ts =>
    exact congrArg (Prod.mk _) (funext fun j => Template.denote_eq same _ _ (ts j).1 (ts j).2)
  | prod x y hx hy => exact congrArg₂ Prod.mk hx hy
  | list x hx => exact hx

include same in
theorem payload_eq {G : Group H} (L : Labels G heads) (t : G.Seed s) (q : Context heads s) :
    L.payload I t q = L.payload J t q := by
  induction t with
  | atom => rfl
  | node i c xs ih =>
    apply congrArg Labels.tuple
    funext j
    exact (ih j _).trans (congrArg (L.payload J (xs j)) (context_eq same _ _))
  | pair _ _ ha hb => exact congrArg₂ prodCarrier (ha _) (hb _)
  | many _ _ ih => exact congrArg Labels.tuple (funext fun j => ih j q)

end Silmaril.Logic.Lem.Datatype.Indexed.Proofs
