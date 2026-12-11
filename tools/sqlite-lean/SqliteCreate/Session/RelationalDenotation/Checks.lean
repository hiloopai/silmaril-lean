module

meta import SqliteCreate.Session.RelationalDenotation

/-! Checked concrete-shell observations for the session-to-D3 denotation adapter. -/

namespace SqliteSession.RelationalDenotation.Checks

-- The actual executable session helper observes the inserted row through a
-- supported point select.  The denotation theorem in the parent module relates
-- `afterInsert` to the detached D3 point-read relation.
#guard (match SqliteSession.execute afterInsert selectStmt with
  | .ok (_, .rows columns rows) => columns == ["value"] && rows == [[.integer 7]]
  | _ => false)

end SqliteSession.RelationalDenotation.Checks
