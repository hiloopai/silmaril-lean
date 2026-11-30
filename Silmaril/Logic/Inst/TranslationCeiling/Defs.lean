module

public import Silmaril.Logic.Inst.Core.Defs
public import Silmaril.Semantics.TranslationCeiling.Defs

@[expose] public section

namespace Silmaril.Inst

universe u₁ v₁ u₂ v₂ w m₁ m₂

/-- Interpret source syntax as sentences and target artifacts as models at a fixed
signature. The chosen comorphism transports the sentence into the target room. -/
def satisfactionCeiling {A : Institution.{u₁, v₁, w, m₁, m₂}}
    {B : Institution.{u₂, v₂, w, m₁, m₂}} {X Y : Type*}
    (f : Comorphism A B) (S : A.Sign) (sentence : X → A.Sen S)
    (model : Y → B.Mod (f.sig S)) : SetRel X Y :=
  {p | B.Sat (model p.2) (f.sen S (sentence p.1))}

end Silmaril.Inst
