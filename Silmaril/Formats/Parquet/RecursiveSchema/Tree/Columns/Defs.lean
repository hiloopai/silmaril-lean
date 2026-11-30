module

/-! A positional traversal that finishes the bound-column pass before reading
any payload. Both passes preserve physical order and stop at the first error. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Columns

variable {Bound : Nat → Type} {Checked Error : Type}

private def bindAll (bind : (column : Nat) → Except Error (Bound column)) :
    (columns : List Nat) →
    Except Error {bound : List (Sigma Bound) // bound.map Sigma.fst = columns}
  | [] => .ok ⟨[], rfl⟩
  | column :: rest => do
    let binding ← bind column
    let ⟨tail, ordered⟩ ← bindAll bind rest
    return ⟨⟨column, binding⟩ :: tail, congrArg (List.cons column) ordered⟩

private def readAll (columnOf : Checked → Nat)
    (read : (column : Nat) → Bound column → Except Error {checked : Checked // columnOf checked = column}) :
    (bindings : List (Sigma Bound)) →
    Except Error {checked : List Checked // checked.map columnOf = bindings.map Sigma.fst}
  | [] => .ok ⟨[], rfl⟩
  | ⟨column, bound⟩ :: rest => do
    let ⟨checked, position⟩ ← read column bound
    let ⟨tail, ordered⟩ ← readAll columnOf read rest
    return ⟨checked :: tail, by simp only [List.map_cons, position, ordered]⟩

public def checked (columnOf : Checked → Nat)
    (bind : (column : Nat) → Except Error (Bound column))
    (read : (column : Nat) → Bound column → Except Error {checked : Checked // columnOf checked = column})
    (columns : List Nat) :
    Except Error {checked : List Checked // checked.map columnOf = columns} := do
  let ⟨bindings, boundOrder⟩ ← bindAll bind columns
  let ⟨leaves, readOrder⟩ ← readAll columnOf read bindings
  return ⟨leaves, readOrder.trans boundOrder⟩

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Columns
