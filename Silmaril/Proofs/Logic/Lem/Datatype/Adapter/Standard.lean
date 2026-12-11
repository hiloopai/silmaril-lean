module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Thms

/-! # Invert the Standard policy on record syntax -/

namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Core Elaboration

variable {P : Prepared} {t : Surface.Target} {ns : Namespace} {ls : List String}
  {e : Surface.ExprNode}

private theorem notGlobal {p k} (h : RecordForm ns ls (.ident p))
    (free : ls.finIdxOf? p.root.val = none) (key : ns.Resolves (components p) k) : False := by
  cases h with
  | select h => exact (h.excludesGlobal.2 free).1 k key

private theorem notResolved {w : World} {u} (h : RecordForm ns ls e)
    (resolved : Resolved w ns ls e u) : False := by
  cases resolved with
  | var eq _ => cases h with | select h => exact h.excludesGlobal.1 eq
  | global _ free key _ => exact notGlobal h free key
  | _ => cases h; contradiction

private theorem classes : GovernsRecords P (Classes.Adapter.rules t) := by
  intro w ns ps ls Γ e h a u
  refine ⟨fun rule => ?_, fun _ step => by cases step <;> cases h <;> contradiction⟩
  cases rule with
  | numeral => cases h; contradiction
  | mk _ _ _ law =>
    obtain ⟨_, _, _, resolved, _⟩ := law
    exact notResolved h resolved

private theorem numeric (D : TypeModel) : GovernsRecords P (Numeric.Adapter.rules t D) := by
  intro w ns ps ls Γ e h a u
  constructor
  · intro call
    cases call with
    | instanceOf _ _ _ free key _ => exact notGlobal h free key
  · rintro cs ⟨_, step⟩
    cases step <;> cases h <;> contradiction

private theorem directives : GovernsRecords P (Directives.Linker.rules t) := by
  intro w ns ps ls Γ e h a u
  constructor
  · intro rule
    cases rule with
    | global _ _ free key _ _ _ => exact notGlobal h free key
  · intro cs step
    cases step; cases h; contradiction

private theorem sugar (p : Standard.Prepared t) :
    GovernsRecords p.groups (Sugar.Adapter.standardRules t p.sets p.sugar) := by
  intro w ns ps ls Γ e h a u
  refine ⟨id, fun _ step => ?_⟩
  have active := step.1
  cases h with
  | record => cases active
  | select h => cases h <;> cases active

public theorem standardRecords (p : Standard.Prepared t) : GovernsRecords p.groups p.rules := by
  unfold Standard.Prepared.rules
  apply GovernsRecords.union
  · intro w ns ps ls Γ e h a u
    refine ⟨fun rule => ?_, fun _ step => (p.noImportStep step).elim⟩
    obtain ⟨_, _, rfl, free, key⟩ := p.importReference rule
    exact notGlobal h free key
  unfold Standard.Prepared.sourceRules Standard.Prepared.coreRules
    Standard.Prepared.termRules Standard.Prepared.syntaxRules Standard.Prepared.viewRules
  repeat' apply GovernsRecords.union
  all_goals try first
    | exact p.groups.governsRecords t
    | exact GovernsRecords.patterns _ _ _
    | exact numeric _
    | exact classes
    | exact directives
    | exact sugar p
    | exact fun _ _ _ _ _ _ _ _ _ => ⟨id, fun _ => False.elim⟩
  all_goals
    intro w ns ps ls Γ e h a u
    refine ⟨fun rule => ?_, fun _ => False.elim⟩
    first
    | obtain ⟨_, lit⟩ := rule; cases lit <;> cases h <;> contradiction
    | cases rule <;> cases h <;> contradiction

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
