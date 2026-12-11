module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Thms
public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Operand
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Opening

/-! # The written recursive operand before closing the formals and dictionaries -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
open Core
open Numeric.Source.Whole (Trees)
open Numeric.Source.Meaning.Varying (Incoming atModel data payloads)
open Numeric.Class.Qualified (Form)

variable {k : Nat} {h : Header k} {w notes s} (o : Origin h w notes s) (i : Fin k)

abbrev Origin.Operand :=
  Numeric.Source.Whole.Operand s.visible (h.plain i) (h.initial i) (o.binding i).body.val (o.row i).rhs.val

def Origin.context (a : o.Operand i) :=
  a.family w.frame (Nonempty.elim o.populated fun v => ⟨v.val, v.property⟩)
    (Form w notes s.visible (h.spec i).needs)

variable {T : TypeModel} (hd : w.types = Numeric.Vector.types T)

/-- One symbolic opening and one tree per width, fixed before varying
the incoming interpretation or supplying solutions. -/
structure Reading where
  inside : o.Operand i
  term : Numeric.Expr w.frag h.ranges (Numeric.Source.ctx inside.locals) inside.result
  original : inside.header.wrap term = (o.row i).checked.term
  trees : Trees w.frame s.visible (o.binding i).body.val (o.context i inside)
  agrees : letI := Numeric.Vector.types T
    ∀ (M : Incoming w.frame) (v : h.Index), data w.frame M → payloads w.frame M v.val v.property term →
      ∀ δ ρ, inside.value hd M (fun _ _ => Form.value (atModel (w := w.frame) hd M)) trees v.val v.property δ ρ =
        (o.row i).checked.term.eval (atModel (w := w.frame) hd M) v.val v.property δ ρ

abbrev Forest := ∀ i, Reading o i hd

/-- The source equation compares the observed public function to
the original operand under its source binders, for every dictionary. -/
def Equations (ys : Forest o hd) (M : Incoming w.frame) (v : h.Index) (δ : TyEnv h.params.types.length)
    (f : @Table (Numeric.Vector.types T) _ _ (h.sig v) δ Id) : Prop :=
  letI := Numeric.Vector.types T
  ∀ i (ds : Env δ (h.domains i v)),
    (ys i).inside.value hd M (fun _ _ => Form.value (atModel (w := w.frame) hd M)) (ys i).trees
      v.val v.property δ (h.locals i v (o.route i) f ds) = h.observe i v f ds

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
