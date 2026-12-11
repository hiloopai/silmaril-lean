module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Defs
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Constrained

/-! # Source licensing and direct meaning of grouped family calls -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained
open Reconstruction.Expression
open Elaboration (World Namespace)
open Core (Term Ctx)
variable {w : World} {i : Adapter.Constrained.Site w} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {b : Core.Ty ps.length}

/-- Equivalent solutions of the full operand equations select the
same factory tree, including its prerequisites. -/
theorem Call.evidence_unique (c : Call i ns ps ls Γ e b)
    {τ : Fin c.use.ref.scheme.arity → Core.Ty ps.length} {t : Core.Ty ps.length}
    (fits : Elaboration.Shape.Fits c.keys.key.val c.keys.domains
      ((Elaboration.Shape.recover c.keys.result).map Subtype.val) τ t)
    (j : Fin (Classes.Symbol.needs c.use.ref.sym).length)
    {x : Classes.Evidence w.frag ((Classes.Symbol.signature c.use.ref.sym).goals c.use.ref.args j)}
    (sel : Classes.Grouping.Choice c.entries (τ ((Classes.Symbol.needs c.use.ref.sym).get j).param) x) :
    x = c.dicts.tree j := by
  rw [c.keys.inst.determined τ t fits] at sel
  exact sel.unique (c.chosen j)

/-- Supplies the original spine and all operand groupings to the
numeric declaration policy. Every child lowers under the joint policy. -/
theorem licensed {target D} (inc : (Adapter.Constrained.rules target D).Included i.policy) :
    Licensed w ns (X := Form i ns ps) code ready :=
  Proofs.licensed inc

/-- Only dictionary projection needs a data model law. All explicit
operands may use other profiles. -/
theorem realizes {D : Core.TypeModel} (M : @Core.Model D w.frag) (δ : Core.TyEnv ps.length)
    (data : M.reduct w.data = Core.Data.model) :
    Realizes (X := Form i ns ps) M δ code ready (meaning M δ) := by
  rintro _ _ _ ⟨c⟩ us _; funext ρ
  exact (c.operands.eval_apply (c.dicts.code w.data) us M δ ρ).trans
    (congrArg (fun f => c.operands.values δ f (fun j => (us j).eval M δ ρ)) (c.dicts.eval data ρ))

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained
