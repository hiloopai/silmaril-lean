module

public import Silmaril.Automata.MaurerInstitution.Bridge.Thms
public import Silmaril.Semantics.MaurerUB.Refinement.Thms
public import Silmaril.Semantics.MaurerWP.Partial.Thms
public import Silmaril.Logic.Institution.Borrowing

@[expose] public section

namespace Silmaril.Automata.MaurerInstitution

/-- One final-state request per allowed input. An empty precondition gives
an empty request family. -/
def requests {S L : Type} (p : S → Prop) (w : List L) (q : S → Prop)
    (s : {x // p x}) : Semantics.MaurerWP.Request L S :=
  ⟨w, s, q⟩

end Silmaril.Automata.MaurerInstitution
