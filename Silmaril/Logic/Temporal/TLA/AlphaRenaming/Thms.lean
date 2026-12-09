module

public import Silmaril.Logic.Temporal.TLA.AlphaRenaming.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.AlphaRenaming

/-! # Alpha-renaming a LET binder preserves resolution and lowered satisfaction

Over the fragment of `Defs`, for a module that resolves:

* `Expr.resolve_rename`: renaming the LET binder declared at a site, with its
  uses in the LET body, to a name that is not in scope there and is declared
  nowhere below keeps every use pointing at the same declaration identity, and
  changes only the spelling recorded for that binding;
* `Spec.resolve_rename`: the same for a whole module and a globally fresh name;
* `Expr.resolve_capture`: a name already in scope at the declaration makes the
  renamed LET a `conflictingName` error there, so a capturing or shadowing
  rename is rejected rather than given a different meaning;
* `Spec.lower_rename` and `Spec.eval_rename`: the renamed module lowers to the
  same term, so the lowered action takes the same value at every rigid
  assignment, source state, target state and witness assignment, under every
  data and Boolean interpretation.

These are statements about the total definitions of `Defs`. That the compiled
resolver and lowering agree with them is a fixture-level check in `Examples`.
-/

public section

namespace Silmaril.Logic.Temporal.TLA.AlphaRenaming

open Resolution
open Surface (Ident)

universe u

/-- Renaming the LET binder at the relative `site` keeps the uses and respells
only the binding declared at `path ++ site`. -/
theorem Expr.resolve_rename {moduleId : ModuleId} {new : Ident} (expr : Expr) {scope : Scope}
    {path site : Path} {uses : List (Path × Reference)} {bindings : List Binding} {renamed : Expr}
    (free : lookup scope new = none) (fresh : expr.declares new = false)
    (resolved : expr.resolve moduleId scope path = .ok (uses, bindings))
    (rename : expr.rename new site = some renamed) :
    renamed.resolve moduleId scope path =
      .ok (uses, respell (.declared ⟨moduleId, path ++ site⟩) new bindings) :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.resolve_rename expr free fresh resolved rename

/-- A rename to a name in scope at the declaration is rejected there. -/
theorem Expr.resolve_capture {moduleId : ModuleId} {scope : Scope} {path : Path}
    {binder new : Ident} {definition body : Expr} {previous : Binding}
    (bound : lookup scope new = some previous) :
    (Expr.letIn new definition (body.subst binder new)).resolve moduleId scope path =
      .error ⟨⟨moduleId, path ++ [.letDecl 0]⟩, .conflictingName (.ident new) previous.id⟩ :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.resolve_capture bound

/-- Renaming a LET binder of a resolved module to a fresh name keeps its
reference table and respells only the binding declared at `[.unit 1, .body] ++ site`. -/
theorem Spec.resolve_rename {moduleId : ModuleId} {spec renamed : Spec} {new : Ident}
    {site : Path} {resolved : Resolved} (fresh : spec.Fresh new)
    (h : spec.resolve moduleId = .ok resolved) (rename : spec.rename new site = some renamed) :
    renamed.resolve moduleId =
      .ok (resolved.respell (.declared ⟨moduleId, [.unit 1, .body] ++ site⟩) new) :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.Spec.resolve_rename fresh h rename

/-- Renaming a LET binder of a resolved module to a fresh name keeps its lowered term. -/
theorem Spec.lower_rename {signature : DataElab.ExternalSignature} {moduleId : ModuleId}
    {spec renamed : Spec} {new : Ident} {site : Path} {resolved : Resolved}
    {term : DataElab.Term signature} (fresh : spec.Fresh new)
    (h : spec.resolve moduleId = .ok resolved) (lowered : spec.lower moduleId = some term)
    (rename : spec.rename new site = some renamed) : renamed.lower moduleId = some term :=
  Proofs.Logic.Temporal.TLA.AlphaRenaming.Spec.lower_rename fresh h lowered rename

/-- Lowered satisfaction is preserved at every pair of endpoints: the renamed
module's lowered term has the original's value under every interpretation,
rigid and source assignment, target assignment and witness assignment. -/
theorem Spec.eval_rename {V : Type u} {signature : DataElab.ExternalSignature}
    {moduleId : ModuleId} {spec renamed : Spec} {new : Ident} {site : Path} {resolved : Resolved}
    {term renamedTerm : DataElab.Term signature} (fresh : spec.Fresh new)
    (h : spec.resolve moduleId = .ok resolved) (lowered : spec.lower moduleId = some term)
    (rename : spec.rename new site = some renamed)
    (renamedLowered : renamed.lower moduleId = some renamedTerm)
    (ops : DataElab.DataOperations V) (B : DataElab.Booleans V)
    (external : DataElab.ExternalInterpretation V signature) (valuation : DataElab.Valuation V)
    (witnesses : Nat → V) (target : BindingId → V) :
    renamedTerm.eval ops B external valuation witnesses target =
      term.eval ops B external valuation witnesses target := by
  rw [Spec.lower_rename fresh h lowered rename] at renamedLowered
  cases renamedLowered
  rfl

end Silmaril.Logic.Temporal.TLA.AlphaRenaming
