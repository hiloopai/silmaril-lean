module

public import Silmaril.Logic.Lem.Library.Adapter.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Primitives

public section

/-! # Lower installed Bool symbols in the designated linker runtime -/

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean

open Library.Adapter (Symbol)
open Library.Boolean (Op)
open HOLLight (Eval)

universe u

variable {base : Core.TypeModel} {v : Elaboration.Frame} {n : Nat} {l : Lem.ToHOL.Layout n}
  {δ : Core.TyEnv n} {N : HOLLight.Model.{u} l.sig} {Γ : List HOLLight.Ty}

/-- `Library.Adapter.installed` supplies realization from a named job.
The lookup ties that evidence to the actual symbol at a use site.
No user constant in the HOL model must implement this operation. -/
theorem installed_eval (o : Op) (hd : v.types = Library.Scalar.types base)
    (c : v.frag.Const (Symbol.boolean o).scheme)
    (h : (Symbol.boolean o).Realized base v)
    (lookup : v.lookup o.key = some ⟨(Symbol.boolean o).scheme, c⟩)
    (A : Lem.ToHOL.AtomEquiv (Library.Scalar.types base) l δ N)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) (η : HOLLight.BoundEnv N ρ Γ) :
    letI := Library.Scalar.types base
    let r : Core.Ref v.frag n := ⟨(Symbol.boolean o).scheme, c, Fin.elim0⟩
    Eval N ρ ν η (primitive o) (Lem.ToHOL.ty l.types r.type)
      (A.encode ρ _ (covered o) (r.eval (v.runtimeAt hd) δ)) := by
  dsimp only
  erw [Symbol.reference_value hd c h lookup Fin.elim0 δ]
  cases o <;> exact primitive_eval _ A ρ ν η

end Silmaril.Logic.Lem.ToIsabelle.Boolean
