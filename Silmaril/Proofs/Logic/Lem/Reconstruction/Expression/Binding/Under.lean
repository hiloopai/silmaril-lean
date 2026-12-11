module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Defs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Proofs
open Core Elaboration
variable {w : World} {ns : Namespace} {ps ls : List String} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {e b : Surface.ExprNode}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
    {t : Tree w.lookup ns ps X ls Γ e a}

private theorem reindex (eq : e = b) (h : t.Meets code ok) : (eq ▸ t).Meets code ok := by
  cases eq; exact h

theorem meets {u : Body w.lookup ns X b} (h : Under u t) (ht : t.Meets code ok) :
    u.tree.Meets code ok := by
  induction h with
  | here => exact ht
  | typed _ ih | lam _ ih => exact ih ht
  | form _ _ _ i same _ ih => exact ih (reindex same (ht.2 i))

end Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Proofs
