module

public import Silmaril.Logic.HOL4.Definition.Thms

@[expose] public section

namespace Silmaril.Logic.HOL4.Definition

variable {O : TypeOps} {S : Signature O}

/-- Keep the parent sentences and add all instances of independent
definitions. Each body uses only the original signature. -/
def parallelTheory {I : Type} (ds : I → Definition S) (E : Set (Sentence S)) :
    Set (kernelRoom O).Sen :=
  (fun t : Sentence S => t.lower) '' E ∪ {t | ∃ i σ, t = ((ds i).equation σ).lower}

end Silmaril.Logic.HOL4.Definition
