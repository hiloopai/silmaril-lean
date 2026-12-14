module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Adequacy.Solution
public import Silmaril.Calculi.Forth.Denotation.Examples.Thms

/-! # A world-dependent handler for the shared recursive poll dictionary -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples
open Typed Concrete
open Denotation.Examples (rules)

def spec : Spec Bool Unit Unit where
  cell _ _ := True
  lit _ := ()
  literal _ := trivial
  flag _ := True
  prim _ e := e = ⟨[], [()]⟩

def sig : Signatures Bool Unit := fun _ => some ⟨[], []⟩

def invoke (n : Bool) : CallType sig n [] [] := ⟨⟨[], []⟩, rfl, [], rfl, rfl⟩

def pushFlag : PrimType spec () [] [()] := ⟨⟨[], [()]⟩, rfl, [], rfl, rfl⟩

def pollBody : HasType spec sig [.prim (), .branch true false] [] [] :=
  .cons (.prim pushFlag) (.cons (.branch trivial (invoke true) (invoke false)) .nil)

/-- The literal in the caller is pending throughout all the recursive calls. -/
def poll : HasType spec sig [.call true, .lit true] [] [()] :=
  .cons (.call (invoke true)) (.cons (.lit true) .nil)

def definitions : Bodies spec sig rules.dict where
  block n _ _ := if n then [.prim (), .branch true false] else []
  found _ _ _ := rfl
  typing
    | true, _, .refl _ => pollBody
    | false, _, .refl _ => .nil

def spinCall (n : Bool) : HasType spec sig [.call n] [] [] :=
  .cons (.call (invoke n)) .nil

def spinBodies : Bodies spec sig Denotation.Examples.spin.dict where
  block n _ _ := [.call n]
  found _ _ _ := rfl
  typing | n, _, .refl _ => spinCall n

variable (m : Type → Type) [Monad m]

/-- The world determines how often the word calls itself. -/
def countdown : Prefix spec (StateT Nat m)
  | _, _, .refl _, x => fun w => pure (x.push (w != 0), w - 1)

def raw : Effects.HandlerM m Bool Unit Nat :=
  fun _ st => pure (.ok ⟨(st.world != 0) :: st.stack, st.world - 1⟩)

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples
