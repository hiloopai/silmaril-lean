module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Binding.Under

/-! # Preservation of expression premises under binding wrappers -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Binding
open Core Elaboration
variable {w : World} {ns : Namespace} {ps ls : List String} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {e b : Surface.ExprNode}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
    {t : Tree w.lookup ns ps X ls Γ e a}

theorem Under.meets {u : Body w.lookup ns X b} (h : Under u t) (ht : t.Meets code ok) :
    u.tree.Meets code ok := Proofs.meets h ht

theorem Focus.lowers (v : Focus t b) (h : Licensed w ns code ok) (ht : t.Meets code ok) :
    Lowers w ns ps v.body.locals v.body.ctx b v.body.type (v.body.tree.emit code).erase :=
  v.body.tree.lowers h (v.under.meets ht)

theorem Focus.eval {T : TypeModel} (v : Focus t b) {M : @Model T w.frag} {δ : TyEnv ps.length}
    {m : Handler X (Site.Value δ)} (hd : M.reduct w.data = Data.model)
    (hl : M.reduct w.lists = Lists.model) (hm : Realizes M δ code ok m) (ht : t.Meets code ok) :
    (v.body.tree.emit code).eval M δ = v.body.tree.denote M δ m :=
  v.body.tree.eval_emit hd hl hm (v.under.meets ht)

end Silmaril.Logic.Lem.Reconstruction.Expression.Binding
