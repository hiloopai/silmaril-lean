module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Batch

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Proofs
open Core Elaboration CrossTarget Observations
variable {ss : Sources} {t : Surface.Target} {d : Standard.Linked t ss}
variable {c : Linked.Certificate d} {C : Linked.Ctors d c.shapes}

theorem value {a} {u : Closed (world d).frag a} {p}
    (h : Aligned d c C u p) : readValue d c C p = eval d u := by
  induction h with
  | bool => rfl
  | role r => exact (embed_eq d c C _).trans ((r.template d c C).law _).symm
  | number _ _ _ _ _ eq => exact (embed_eq d c C _).trans eq
  | app _ _ f x => exact congr f x

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Proofs
