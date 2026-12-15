module

public import Silmaril.SSA.SSANesting.Finite.Typed.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Example.Thms

/-! The internal jumps and binding dependencies of Neel Krishnaswami's §3.6 examples. -/

@[expose] public section

namespace SSA.Ord.NestingExamples

/-- One representative variable per binder. Input uses and exits are omitted. -/
def diagram {k : Nat} (out : Option (Fin k) → List (Fin k))
    (read : Option (Fin k) → List (Option (Fin k))) : Flow (Fin k) (Option (Fin k)) (Fin k) where
  use n := {x | x ∈ read n}
  bound n := {n}
  inp := ∅
  jump n := {i | i ∈ out n}
  lab := id
  exit := ∅
  bound_disj h h' := h.symm.trans h'
  inp_disj h := h.elim
  lab_inj _ _ h := h
  lab_exit _ h := h

/-- Main branches to b or c. Dead u uses bindings of both. -/
abbrev fork := diagram (k := 3)
  (fun n => if n = none then [0, 1] else [])
  (fun n => if n = some 2 then [some 0, some 1] else [])

/-- Main → a → b. Only b uses a nonlocal variable, from main. -/
abbrev chain := diagram (k := 2)
  (fun n => if n = none then [0] else if n = some 0 then [1] else [])
  (fun n => if n = some 1 then [none] else [])

/-- Main → a → b → c. Only c uses a nonlocal variable, from main. -/
abbrev longer := diagram (k := 3)
  (fun n => if n = none then [0] else if n = some 0 then [1] else if n = some 1 then [2] else [])
  (fun n => if n = some 2 then [none] else [])

/-- In this tree a owns c and b is a sibling of a. -/
def middle (i : Fin 3) : Option (Fin 3) := if i = 2 then some 0 else none

/-- Dead a and b use each other's variables. -/
abbrev cycle := diagram (k := 2) (fun _ => [])
  (fun n => if n = some 0 then [some 1] else if n = some 1 then [some 0] else [])

/-- A locally typed but ill-scoped interface. The assumption is its own let binding. -/
def selfUse : Iface Example.sig [] [.unit] where
  N := []
  use _ := [.unit]
  bnd _ := [.unit]
  jmp _ := [.unit]
  useName n _ x := .bnd n x
  jmpName _ _ x := .exit x

/-- Main reads the assumed name on the right-hand side of its defining let. -/
def selfUseProg : Prog selfUse where
  blk
    | none => .let_ (.var .z) (.end_ (.br .z (.var .z)))
    | some b => nomatch b.2

end SSA.Ord.NestingExamples
