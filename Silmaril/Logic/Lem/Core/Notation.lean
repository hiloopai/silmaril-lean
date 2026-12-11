module

public import Silmaril.Logic.Lem.Core.Defs

/-! # Scoped Lean notation for typed application and shallow definitions -/

public section

namespace Silmaril.Logic.Lem.Core

/-- Left-associated curried application. Arguments are intrinsic Lean terms. -/
scoped macro "lem_app% " fn:term:max "[" xs:term,+ "]" : term => do
  let mut t := fn
  for x in xs.getElems do
    t ← `(Term.app $t $x)
  return t

/-- Interpret a closed declaration in a model, listing the pointed type
parameters in declaration order. Lean checks the arity and result type. -/
scoped macro "lem_value% " m:term:max "[" as:term,* "]" t:term:max : term => do
  let mut δ ← `(Fin.elim0)
  for a in as.getElems.reverse do
    δ ← `(Fin.cases (motive := fun _ => HOL.Pointed) $a $δ)
  let n := Lean.quote as.getElems.size
  `(Term.value $m $t ($δ : TyEnv $n))

end Silmaril.Logic.Lem.Core
