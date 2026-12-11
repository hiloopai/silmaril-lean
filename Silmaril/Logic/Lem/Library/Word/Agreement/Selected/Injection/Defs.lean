module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Basis
import all Silmaril.Logic.Lem.Shallow.Standard

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection
open Elaboration CrossTarget Core
open scoped Shallow

abbrev natural := Symbol.sized .fromNatural
abbrev widen : Scheme := ⟨0, Scalar.natural.arr Scalar.integer⟩
def widenKey : Key := ["Num","integerFromNatural"]
abbrev dict : Ty 1 := .prod .nat .bool

def proxy {F : Fragment} (x : F.Const Symbol.fromInt.scheme) (a : F.Const widen) : Body F natural.scheme :=
  .lam (a := dict) (.lam (a := Scalar.natural) (.app
    ((Ref.mk _ x Ty.param).term Symbol.fromInt.scheme.body.subst_id)
    (.app ((Ref.mk _ a Fin.elim0).term rfl) (.var 0))))

variable {ss : Sources} (h : Standard.Linked .hol ss)

def integerOfNat (D : TypeModel) : Numbers.Op (Numbers.Rational.types D) :=
  ⟨"Num", "integerFromNatural", .arr Scalar.natural Scalar.integer, Int.ofNat⟩

theorem lookup : h.prepared.numbers.lookup widenKey = some (integerOfNat h.prepared.types) := by lem_rfl

abbrev P := Standard.wordProfile h.prepared.size
abbrev D := (P h).types h.prepared.types
theorem carriers : (world h).types = D h :=
  h.development.files.extension.types_eq.trans h.prepared.machine.eq_types.symm

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection
