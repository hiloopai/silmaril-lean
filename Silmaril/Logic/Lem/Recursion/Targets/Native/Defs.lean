module

public import Silmaril.Logic.HOL4.FromLem.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Comparison

/-! # Testing an independently implemented recursive function

The unfolding operator is over the *old* fragment. The proposed
implementation can be any checked expression in the target signature.
In particular the translation of the operator needs no slot for the
implementation. Each equation checks one type assignment.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Native
open Core

variable {F : Fragment} {n : Nat} {a : Ty n}

/-- The identified value exists and is the only solution at this assignment. -/
def Determines {D : TypeModel} (s : Term F Fin.elim0 (.arr a a))
    (M : Model F) (δ : TyEnv n) (v : Val δ a) : Prop :=
  ∀ x, x = s.value M δ x ↔ x = v

/-- The HOL4 equation accepts named or inlined implementations of imports. -/
def hol4Equation {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (g : HOL4.FromLem.Globals B F S n) (σ : Fin n → HOL4.Ty O 0)
    (s : Term F Fin.elim0 (.arr a a)) (x : HOL4.Term S [] ((HOL4.FromLem.ty B a).subst σ)) :
    HOL4.Sentence S :=
  .eq x (.app ((HOL4.FromLem.translateWith g s (Δ := []) fun i => i.elim0).subst σ) x)

/-- The hypothesis-free sequent can also be imported into Isabelle/Pure. -/
def equation {l : ToHOL.Layout n} {b : ToHOL.Binding F l} {s : Term F Fin.elim0 (.arr a a)}
    {u : HOLLight.Tm} (e : ToHOL.Represents b 0 s u) (h : ToHOL.Fits l.types Fin.elim0 [])
    (x : HOLLight.Checked l.sig [] (ToHOL.ty l.types a)) : Institution.Metatheory.HOL.Seq l.sign :=
  .closed (.equal _ x.term (.app u x.term))
    (.equal x.typing.wf x.typing (.app (e.typed (Δ := []) h) x.typing))

end Silmaril.Logic.Lem.Recursion.Native
