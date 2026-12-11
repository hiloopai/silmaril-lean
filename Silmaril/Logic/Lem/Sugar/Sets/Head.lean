module

public import Silmaril.Logic.Lem.Core.Defs

/-! # The set constructor shared by source grouping and interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Sets
open Core

abbrev head : TypeCtor := ⟨[], "set", 1, 0⟩

def ty {n : Nat} (a : Ty n) : Ty n := .named head Fin.elim0 (fun _ => a)

end Silmaril.Logic.Lem.Sugar.Sets
