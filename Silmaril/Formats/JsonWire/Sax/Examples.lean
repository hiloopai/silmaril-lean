module

import Silmaril.Formats.JsonWire.Sax.Thms

namespace Silmaril.Formats.JsonWire.Sax

private def nested : Ast :=
  .map (.objCons [120] (.list .nil)
    (.objCons [120] (.scalar (some (.number ⟨true, 0, -2⟩))) .objNil))

example : read? [.startObject, .key [120], .startArray, .endArray, .key [120],
    .scalar (some (.number ⟨true, 0, -2⟩)), .endObject] = some nested :=
  read?_events nested

example (v : Ast) : readPrefix? (events v ++ [.endObject]) = some (v, [.endObject]) :=
  (readPrefix?_eq_some_iff _ _ _).2 rfl

example : read? (N := Decimal) [.startObject, .key [], .endObject] = none := rfl
example : read? (N := Decimal) [.startArray, .endObject] = none := rfl
example : read? (N := Decimal) [.scalar none, .scalar none] = none := rfl
example : read? (N := Decimal) [] = none := rfl

end Silmaril.Formats.JsonWire.Sax
