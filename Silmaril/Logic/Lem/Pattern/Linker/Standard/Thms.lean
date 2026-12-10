module

public import Silmaril.Logic.Lem.Pattern.Linker.Composition.Thms
public import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Standard

/-! # First-match origins and source bindings in the standard Lem client -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker
open Elaboration

variable {target : Surface.Target} {sources : Sources} {e : Surface.ExprNode}
  {ts : Surface.Targets} {b : Surface.Binding Surface.Expr}

/-- The standard rules cannot bypass a required pattern step, even
beneath ordinary leading parameters and transparent wrappers. -/
theorem GovernedExpr.standard (p : Standard.Prepared target) (he : Encloses e) :
    GovernedExpr p.patterns p.rules e :=
  Proofs.standardExpr p he

theorem Governed.standard (p : Standard.Prepared target) (hn : bindingRhs b = none) :
    Governed p.patterns p.rules (.value (.plain ts b)) :=
  Proofs.standardDecl p hn

/-- Even when the input has only a Core type, explicit tuple groups
across all source arms agree. This applies to both matches and functions. -/
theorem standard_case_arities (p : Standard.Prepared target) {v : World} {ns ps ls Γ src a code}
    {rows : Expression.Rows} (hr : v.rules = some p.rules)
    (h : Lowers v ns ps ls Γ (.cases src rows) a code) : TupleArity.Consistent rows.arities :=
  (origin_in h hr (.standard p (.here True.intro)) True.intro).case_arities

/-- An active destructuring declaration in the parsed files has its
simultaneous interpretation in the final runtime. -/
theorem standard_bindings (d : Standard.Linked target sources) {k}
    (src : InSources d.source.inputs k (.value (.plain ts b)))
    (on : selected target ts = true) (hn : bindingRhs b = none) :
    SourceBindings d.prepared.patterns d.development.world k (.value (.plain ts b)) :=
  source_bindings_in d.development src on hn (.standard d.prepared hn)

/-- The installed symbol agrees with a typed expansion of the patterned
definition at every type assignment, including after later imports. -/
theorem standard_definition (d : Standard.Linked target sources) {k ns spec rhs}
    (job : Job.definition k ns spec rhs ∈ d.development.files.jobs) (he : Encloses rhs.val) :
    ∃ (sig : Signature) (u : SavedBody d.development.world.runtime d.development.world.lookup k),
      (∀ s ∈ spec, s = sig) ∧ u.scheme = sig.scheme ∧
      EnclosedOrigin d.prepared.patterns d.development.world ns sig.params [] rhs.val u.term :=
  definition_origin (d.development.defines job) d.development.files.extension.rules_eq
    (fun h => .standard d.prepared h) he

end Silmaril.Logic.Lem.Pattern.Linker
