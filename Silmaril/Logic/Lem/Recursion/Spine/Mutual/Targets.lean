module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Compile
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Mutual.Targets

/-! # One interpretation for the simultaneous target equations -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Branches
open Core
variable {n k : Nat} {F : Fragment} {S : Signature n k} {a : Ty n} {p : Positions S a}
  {T : TypeModel} (u : Branches F p) (D : Hom Data.fragment F) (L : Hom Lists.fragment F)
  (M : Model F) (hd : M.reduct D = Data.model) (hl : M.reduct L = Lists.model)
include hd hl

theorem body_eval (δ : TyEnv n) (f : Env δ (HigherOrder.Mutual.ctx S)) (i : Fin k) :
    (u.bodies D L i).eval M δ f = (p i).diagonal fun xs => (p i).ignore (u.row M δ f i xs) :=
  Proofs.body_eval u D L M hd hl δ f i

theorem targets_iff (Y : Model S.fragment) :
    ClosedTargets (HigherOrder.Mutual.sides (u.bodies D L)) (M.sum Y) ↔ u.Valid M Y :=
  Proofs.targets_iff u D L M hd hl Y

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Branches
