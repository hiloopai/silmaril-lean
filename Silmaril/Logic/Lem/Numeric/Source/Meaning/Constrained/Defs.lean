module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Call
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Defs

/-! # Qualified calls to admitted numeric families -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained
open Reconstruction.Expression
open Elaboration (World Namespace)
open Core (Term Ctx)
open Adapter.Constrained (Callee Instance Selection)
open Classes.Adapter (dictionaries Installed Spine)
open Classes.Reconstruction (Arguments)
open Classes.Reconstruction.Indexed (Operands clearDomains)

variable {w : World} {i : Adapter.Constrained.Site w} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {b : Core.Ty ps.length}

/-- One canonical family instance and all the written operands. The
dictionary trees are selected at the original source grouping. -/
structure Call (i : Adapter.Constrained.Site w) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) (b : Core.Ty ps.length) where
  path : Surface.Path
  args : List Surface.Expr
  origin : Spine e path args
  free : ls.finIdxOf? path.root.val = none
  callee : Callee i ns path
  use : Instance callee ps.length
  operands : Operands ps use.ref.type args b
  keys : Adapter.InstanceKeys (Classes.Link.view w ((i.inventory ns).context.names w)) ns ps ls
    (.empty Γ) args use.ref.scheme use.ref.args
  result : keys.result = b
  entries : List (Classes.Entry w.frag)
  installed : Installed w (i.inventory ns).context.factories entries
  dicts : Arguments (dictionaries ls Γ) use.ref.sym use.ref.args
  chosen : ∀ j, Classes.Grouping.Choice entries (keys.inst.args ((Classes.Symbol.needs use.ref.sym).get j).param).val
    (dicts.tree j)

inductive Form (i : Adapter.Constrained.Site w) (ns : Namespace) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | call {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {b : Core.Ty ps.length} (c : Call i ns ps ls Γ e b) :
      Form i ns ps ⟨ls, Γ, e, b⟩ (c.operands.sites ls Γ)

/-- Reject a partial application if a later argument could still
disambiguate a tuple carrier. -/
def ready : Condition (Form i ns ps) w.frag := fun {q _ _} _ _ => clearDomains q.type

def code : Handler (Form i ns ps) (Site.Code w.frag)
  | _, _, _, .call c, us => c.operands.apply (c.dicts.code w.data) us

def meaning {D : Core.TypeModel} (M : @Core.Model D w.frag) (δ : Core.TyEnv ps.length) :
    Handler (Form i ns ps) (Site.Value δ)
  | _, _, _, .call c, children => fun ρ =>
    c.operands.values δ (c.dicts.meaning M δ ρ) (fun j => children j ρ)

def Call.selection (c : Call i ns ps ls Γ e b) : Selection (ls := ls) c.use (.empty Γ) c.args :=
  ⟨c.keys, c.entries, c.installed, c.dicts.term, fun j => ⟨_, c.chosen j, c.dicts.builds j⟩⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained
