module

public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.Indreln.Compile.Thms

@[expose] public section

/-! # Closed HOL4 definitions for linked positive Lem predicates -/

namespace Silmaril.Logic.HOL4.FromLem.Positive

open Lem Family Lem.Indreln

variable {F : Core.Fragment} {n m : Nat} {T : Core.TypeModel}
variable {σ : Lem.Indreln.Signature n m} (V : Vocabulary n) (B : Block F σ)

/-- Each member uses the joint predicate quantification of the entire
block. Its body is closed in a separate ground specialization. -/
def declaration (i : Fin m) := Family.define V (Compile.declaration B i) (B.names i)

noncomputable def predicates (M : Core.Model F) (δ : Core.TyEnv n) : Core.Env δ (predicateTypes σ) :=
  fun i => Family.read V (Compile.declaration B i) (B.names i) (Compile.model M) δ

end Silmaril.Logic.HOL4.FromLem.Positive
