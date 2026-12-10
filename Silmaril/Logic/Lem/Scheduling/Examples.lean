module

import Silmaril.Logic.Lem.Scheduling.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Reordering a checked batch and observing incompatible instance priorities -/

namespace Silmaril.Logic.Lem.Elaboration.Scheduling
open Indreln.Source.Adapter (Layouts)

-- Resubmitting the checked order reproduces the complete development.
example {t xs} {d : Σ p : Standard.Prepared t, DevelopmentWith p.rules p.types xs}
    (ok : Standard.linkFiles t xs = .ok d)
    (same : Layouts.prepare t d.2.order = Layouts.prepare t xs) :
    Standard.linkFiles t d.2.order = .ok ⟨d.1, Build.reindex d.2.perm.symm d.2⟩ := by
  have s := Standard.linkFiles_schedule ok
  rw [Standard.linkFiles_eq_of_schedule (.of_ordered s.ordered) s same, ok]
  rfl

-- Executable regressions on parsed source. Measure the same qualified
-- assertion under each order, independently of the order of the claims.
private def base := ("base.lem", "class (Flag 'a) val flag : 'a -> bool end")
private def left := ("left.lem", "open import Base instance (Flag bool) let flag x = true end")
private def right := ("right.lem", "open import Base instance (Flag bool) let flag x = false end")
private def client := ("client.lem", "import Left Right let answer = Base.flag true assert test : answer")

private def test (t : Surface.Target) (ss : Sources) : Option Bool :=
  match Standard.linkSources t ss with
  | .error _ => none
  | .ok d => (d.development.claim? ["Client", "test"]).map Claim.run

-- Both sibling orders are legal. The most recent visible instance wins.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  test t [base, left, right, client] == some false &&
  test t [base, right, left, client] == some true &&
  test t [base, client, right, left] == some false

-- A hidden sibling supplies no dictionary in this client.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  test t [base, left, right, ("client.lem", "import Left assert test : Base.flag true")] == some true

-- With a blocked head the smallest missing name takes priority over
-- both input order and the order of the import group.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  ["import Right Left", "import Right Left Left", "import Left import Right import Left",
    "import Base Right Left", "open import Right Left"].all fun imports =>
    let use := ("client.lem", imports ++ " module M = Base assert test : M.flag true")
    test t [use, right, left, base] == some false

private def names (ss : Sources) :=
  (Standard.linkSources .hol ss).map fun d => d.development.order.map (·.filename)

-- Resume each blocked file after processing its prerequisites.
#guard (names [("client.lem", "import Mid Left"), ("mid.lem", "import Right"),
  right, ("extra.lem", "let x = true"), left, base]).toOption ==
  some ["base.lem", "left.lem", "right.lem", "mid.lem", "client.lem", "extra.lem"]

-- A cycle at the head is still a cycle with a ready unrelated file.
#guard !(names [("a.lem", "import B"), ("b.lem", "import A"), base]).isOk

end Silmaril.Logic.Lem.Elaboration.Scheduling
