module

public import Silmaril.Formats.Arrow.Writer.Defs

/-! Pack the flat nullable observations accepted by the checked IPC writer. -/

public section

namespace Silmaril.Formats.Arrow.Writer

private def int32Cell : Value → Except Error Int32
  | .int32 n => .ok n
  | _ => .error (.malformed .batchLayout)

private def utf8Cell : Value → Except Error String
  | .utf8 text => .ok text
  | _ => .error (.malformed .batchLayout)

def packColumn : Field → Column → Except Error NamedColumn
  | ⟨name, nullable, .int32⟩, slots =>
    (slots.mapM (Option.mapM int32Cell)).map fun values => ⟨name, nullable, .int32 values⟩
  | ⟨name, nullable, .utf8⟩, slots =>
    (slots.mapM (Option.mapM utf8Cell)).map fun values => ⟨name, nullable, .utf8 values⟩

private def splitRow : Row → Except Error (Option Value × Row)
  | [] => .error (.malformed .batchLayout)
  | cell :: rest => .ok (cell, rest)

private def packColumns : List Field → List Row → Except Error (List NamedColumn)
  | [], rows =>
    if rows.all List.isEmpty then .ok [] else .error (.malformed .batchLayout)
  | field :: fields, rows => do
    let split ← rows.mapM splitRow
    let column ← packColumn field (split.map Prod.fst)
    return column :: (← packColumns fields (split.map Prod.snd))

/-- Transpose row observations by the declared field order and check the
width and value tags. Retain explicit row counts for a zero-column schema. -/
def packRows (fields : List Field) (rows : List Row) : Except Error BatchInput :=
  (packColumns fields rows).map fun columns => ⟨rows.length, columns⟩

end Silmaril.Formats.Arrow.Writer
