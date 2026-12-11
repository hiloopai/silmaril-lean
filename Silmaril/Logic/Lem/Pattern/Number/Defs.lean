module

public import Silmaril.Logic.Lem.Pattern.Primitives.Thms

/-! # Guarded offsets in the ordinary pattern language -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Number
open Core

variable [TypeModel] [Observations] {n : Nat} {F : Fragment} {M : Model F} {a b : Ty n}

/-- A test and selector at a fixed threshold. On a finite carrier,
addition can be a permutation even when the test rejects some inputs. -/
structure Offset (M : Model F) (a : Ty n) where
  atLeast : Field M a .bool
  subtract : Field M a a

variable (o : Offset M a) (P : Includes M Primitives.model)

/-- Both projections see the original input, before binding the difference. -/
def Offset.pat (name : String) : Pat M a :=
  .both (.via o.atLeast.view (Constant.bool P true).pat) (.via o.subtract.view (.bind name))

def Offset.clause {l : Locals n} (name : String) (body : Term F (l.ctx.push a) b) :
    Clause M l a b :=
  ⟨o.pat P name, by change [name].Nodup; simp, body⟩

def Offset.nat (k : Nat) : Offset M (.nat : Ty n) where
  atLeast := ⟨(Primitives.atLeast k).map P.hom, (View.offset P k).test, fun _ _ _ => rfl, none⟩
  subtract := ⟨(Primitives.subtract k).map P.hom, (View.offset P k).select, fun _ _ _ => rfl, none⟩

end Silmaril.Logic.Lem.Pattern.Number
