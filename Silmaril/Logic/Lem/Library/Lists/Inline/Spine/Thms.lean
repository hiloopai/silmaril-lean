module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Spine.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Inline.Spine

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Literal
open Core Recursion.Spine

variable {F : Fragment} {I : TypeModel}

theorem valueIn (M : Model F) (data : Hom Data.fragment F) (lists : Hom Core.Lists.fragment F)
    (hd : M.reduct data = Data.model) (hl : M.reduct lists = Core.Lists.model)
    {d : Op} {c : F.Const Cons.scheme} (impl : ∀ δ, M _ c δ = List.cons)
    {e : Arms F elt ty} (h : e = armsIn d c) (q : Compiled e) (δ : TyEnv 1) :
    (q.body data lists).value M δ = expected d :=
  Proofs.valueIn M data lists hd hl impl h q δ

end Silmaril.Logic.Lem.Library.Lists.Inline.Literal
