module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Inline.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint

/-- Change the atom interpretation while preserving empty and set union.
Names, occurrence paths, and the selected inline bodies are unchanged. -/
structure Transfer where
  atoms : Atoms → Atoms
  empty : atoms [] = []
  join : ∀ xs ys, atoms (union xs ys) = union (atoms xs) (atoms ys)

@[expose] def Transfer.env (t : Transfer) (e : Env) : Env := fun k => (e k).map t.atoms

@[expose] def Transfer.output (t : Transfer) (v : Value) : Value := ⟨t.env v.env,t.atoms v.atoms⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint
