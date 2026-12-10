module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Defs
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Datatype
open Lem.Datatype (Header Group Sizes)

variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {O : TypeOps}
  {p : Mapping.Plan} {B : Library O} {S : Signature O} (b : Bindings G ν p B S)

theorem injective : Function.Injective b.link.name := by
  rintro ⟨_, ⟨i,c⟩⟩ ⟨_, ⟨j,d⟩⟩ e
  have eq := List.inj_on_of_nodup_map p.property.2.1 (b i c).listed (b j d).listed e
  have id := (b i c).resolved
  rw [eq, (b j d).resolved] at id
  cases Option.some.inj id
  rfl

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype
