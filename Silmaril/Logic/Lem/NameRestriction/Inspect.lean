module

public import Silmaril.Logic.Lem.NameRestriction.Check
public import Silmaril.Logic.Lem.NameRestriction.Inactive
public import Silmaril.Logic.Lem.Elaboration.Code.Check

/-! # Check excluded bodies without publishing any symbol or claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.NameRestriction
open Elaboration

def inspectSite (rs : Table) (prev : Specs) (fuel : Nat) (w : World)
    (hooks : Hooks w.rules w.types) (s : Scope) (span : Surface.Span) :
    (d : Surface.DeclNode) → Check {next // Alternative rs w prev s d next}
  | .value (.plain _ b) =>
    match hb : bindingRhs b with
    | none => reject span "unsupported target-specific binding"
    | some (x, e) => do
      let a ← checkDefinitionKeys (some (s.key x.val)) fuel w (hooks.runGroup w rfl rfl)
        (hooks.propose w rfl rfl) s.visible e (s.pending.lookup x.val <|> prev.lookup (s.key x.val))
      let h ← validate s.visible rs fuel [] Fin.elim0 e a.body.term.erase
      return ⟨(s.key x.val, a.sig) :: prev, x, e, a.sig, a.body, hb, a.agrees, h.down, rfl⟩
  | .claim k _ _ e => do
    let b ← checkClaimKeys fuel w (hooks.runGroup w rfl rfl) s.visible k e
    let h ← checkBody rs fuel e.span b
    return ⟨prev, ⟨b, h.down⟩, rfl⟩
  | .value _ | .relations .. => reject span "cannot check restricted variable names in an inactive declaration"
  | .modules .. | .moduleAlias .. | .moduleDef .. | .spec .. | .types .. | .classDef ..
  | .instanceDef .. | .directive .. | .backendModules .. => .ok ⟨prev, rfl⟩

def inspectSites (rs : Table) (fuel : Nat) (w : World) (hooks : Hooks w.rules w.types) :
    (prev : Specs) → (sites : Alternatives) → Check (PLift (Inspects rs w prev sites))
  | _, [] => .ok ⟨.done⟩
  | prev, q :: rest => do
    let h ← inspectSite rs prev fuel w hooks q.1 q.2.span q.2.val
    let g ← inspectSites rs fuel w hooks h.val rest
    return ⟨.step h.property g.down⟩

/-- An unrestricted file needs neither the trace nor the final hooks to reduce this check. -/
def inspect {t s ds out jobs sites w v} (rs : Table) (fuel : Nat) (hooks : Hooks w.rules w.types)
    (code : Code w jobs v) (trace : Trace t s ds out jobs sites) :
    Check (PLift (rs ≠ [] → CodeOK rs code ∧ Inspected t rs jobs v s ds out)) :=
  if empty : rs = [] then .ok ⟨fun h => (h empty).elim⟩
  else do
    let h ← checkCode rs fuel code
    let g ← inspectSites rs fuel v (hooks.forward code.extension) [] sites
    return ⟨fun _ => ⟨h.down, sites, trace, g.down⟩⟩

end Silmaril.Logic.Lem.NameRestriction
