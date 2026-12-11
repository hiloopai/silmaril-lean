module

public import Silmaril.Logic.Lem.Library.Scalar.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Thms
public import Silmaril.Logic.Lem.Pattern.Primitives.Thms

/-! # Pattern tests and selectors on the nominal string carrier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Patterns
open Core Pattern
open Datatype.Adapter
open Scalar (string char)

def byteBits (s : List UInt8) : Bits := .list (fun _ => .zero) s

/-- Preserve all datatype locations except the protected scalar heads.
The additional bits distinguish empty strings and successive tails. -/
def table {D base : TypeModel} (T : Coverage.Table D) (h : D = Scalar.types base) :
    Coverage.Table D where
  lookup c := if c == Scalar.head [] "string" || c == Scalar.head [] "char" then none else T c
  indexed c := if c == Scalar.head [] "string" || c == Scalar.head [] "char" then none else T.indexed c
  fixed c := if e : c = Scalar.head [] "string" then by
      subst c; subst D
      exact fun _ _ => byteBits
    else if c == Scalar.head [] "char" then fun _ _ _ => .zero else T.fixed c

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  {n d : Nat} {Γ : Ctx n d}

structure Kit (base : TypeModel) {F : Fragment} (M : @Model (Scalar.types base) F) where
  scalar : @Includes (Scalar.types base) _ _ M (Scalar.model base)
  lists : @Includes (Scalar.types base) _ _ M (@Core.Lists.model (Scalar.types base))
  data : @Includes (Scalar.types base) _ _ M (@Data.model (Scalar.types base))
  tests : @Includes (Scalar.types base) _ _ M (@Primitives.model (Scalar.types base))

namespace Kit
variable (k : Kit base M)

def explode (s : Term F Γ string) : Term F Γ (.list char) :=
  letI := Scalar.types base
  .app (Scalar.External.toCharList.term.map k.scalar.hom) s

def implode (s : Term F Γ (.list char)) : Term F Γ string :=
  letI := Scalar.types base
  .app (Scalar.External.toString.term.map k.scalar.hom) s

def empty : Closed F (string : Ty n) :=
  letI := Scalar.types base
  (Scalar.litString []).map k.scalar.hom

def isEmpty (s : Term F Γ string) : Term F Γ .bool :=
  letI := Scalar.types base
  .app ((Primitives.empty char).map k.tests.hom) (k.explode s)

def nonempty (s : Term F Γ string) : Term F Γ .bool :=
  letI := Scalar.types base
  .app ((Primitives.nonempty char).map k.tests.hom) (k.explode s)

def make : Closed F (.arr (.prod char string) (string : Ty n)) :=
  letI := Scalar.types base
  let x : Term F (Ctx.push (Fin.elim0 : Ctx n 0) (.prod char string)) (.prod char string) := .var 0
  let c := Term.app ((Data.fst char string).map k.data.hom) x
  let s := Term.app ((Data.snd char string).map k.data.hom) x
  .lam (k.implode (.app (.app ((Core.Lists.cons char).map k.lists.hom) c) (k.explode s)))

def split (s : Term F Γ string) : Term F Γ (.prod char string) :=
  letI := Scalar.types base
  let pair := Term.app ((Primitives.uncons char).map k.tests.hom) (k.explode s)
  let c := Term.app ((Data.fst char (.list char)).map k.data.hom) pair
  let cs := Term.app ((Data.snd char (.list char)).map k.data.hom) pair
  .app (.app ((Data.pair char string).map k.data.hom) c) (k.implode cs)

end Kit
end Silmaril.Logic.Lem.Library.Strings.Patterns
