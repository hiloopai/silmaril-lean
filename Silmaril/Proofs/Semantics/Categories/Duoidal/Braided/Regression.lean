module

import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Silmaril.Semantics.Categories.Duoidal.Braided.Defs

namespace Silmaril.Proofs.Semantics.Categories.Duoidal

open Silmaril.Semantics.Categories.Duoidal

-- On types and functions, interchange transposes the two middle coordinates.
example {A B X Y : Type} (a : A) (b : B) (x : X) (y : Y) :
    (Structure.ofBraided (C := Type)).χ A B X Y ((a, b), (x, y)) = ((a, x), (b, y)) := rfl

end Silmaril.Proofs.Semantics.Categories.Duoidal
