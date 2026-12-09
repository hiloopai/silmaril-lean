module

import Silmaril.Machine.SQLite.Parser.Relational.Thms

/-! Consumer checks for the point-read parser relational adapter. -/

namespace Silmaril.Machine.SQLite.Parser

open Silmaril.SQLite.Relational.CatalogExecutor (Names)

private def point : Statement := ⟨"items", "value"⟩

example : point.toRelational.source = (⟨"items", "value"⟩ : Names) := rfl

example : Statement.ofRelational point.toRelational = some point := by
  exact Statement.ofRelational_toRelational (by decide)

example : (parse (printTokens point)).map Statement.toRelational = some point.toRelational := by
  exact parse_printTokens_toRelational (by decide)

example : Statement.ofRelational (⟨⟨"select", "value"⟩⟩ :
    Silmaril.SQLite.Relational.Statement Names) = none := by
  rfl

end Silmaril.Machine.SQLite.Parser
