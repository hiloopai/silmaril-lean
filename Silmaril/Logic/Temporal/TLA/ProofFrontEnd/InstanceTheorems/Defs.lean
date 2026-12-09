module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Instances.Defs

/-! # Theorems imported through a nullary INSTANCE with constant replacements

Specifying Systems §17.5.5 and TLA+ Version 2 §7.7: `I == INSTANCE M WITH …`
imports each theorem `T` of `M` as `ASSUME A₁, …, Aₖ PROVE T`, with the WITH
substitution applied to the `Aᵢ` and `T`. Instantiation adds no assumption of
`M` to the host and asks the host to prove nothing. A host can use `T` only by
supplying the substituted premises. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems

open Resolution DataElab

universe u

public section

/-- A conditional judgment: the premises together give the goal. -/
structure Claim where
  premises : List Proposition
  goal : Proposition

/-- Every valuation that satisfies the premises satisfies the goal. -/
@[expose] def Claim.Valid {V : Type u} (claim : Claim) (model : Interpretation V) : Prop :=
  ∀ valuation : Valuation V,
    (∀ premise ∈ claim.premises, premise.holds model valuation) → claim.goal.holds model valuation

/-- The library judgment certified for a theorem without local hypotheses: its
preceding module assumptions give its goal. -/
@[expose] def libraryClaim (obligation : Obligation) : Claim :=
  ⟨obligation.assumptions.map (·.proposition), obligation.goal⟩

/-- Read every rigid declaration `x` at `rename x`. Unrenamed identities keep their value. -/
@[expose] def renamedValuation {V : Type u} (rename : BindingId → Option BindingId)
    (valuation : Valuation V) : Valuation V :=
  { valuation with rigid := fun id => valuation.rigid ((rename id).getD id) }

/-- `host` is `library` with every rigid declaration `x` replaced by `rename x`.
The check fails on an unrenamed rigid declaration, a flexible or primed read,
an external application and every construct outside equality, membership,
the Boolean connectives, IF and unbounded quantifiers. Binder slots must agree. -/
@[expose] def renames (rename : BindingId → Option BindingId) :
    Term noPrimitives → Term noPrimitives → Bool
  | .rigid x, .rigid y => decide (rename x = some y)
  | .witness a, .witness b => a == b
  | .numeral a, .numeral b => a == b
  | .boolean a, .boolean b => a == b
  | .booleanSet, .booleanSet => true
  | .eq n l r, .eq m l' r' => n == m && renames rename l l' && renames rename r r'
  | .mem n l r, .mem m l' r' => n == m && renames rename l l' && renames rename r r'
  | .not a, .not b => renames rename a b
  | .logic op l r, .logic op' l' r' =>
    decide (op = op') && renames rename l l' && renames rename r r'
  | .ite c y n, .ite c' y' n' =>
    renames rename c c' && renames rename y y' && renames rename n n'
  | .quant kind slot none body, .quant kind' slot' none body' =>
    sameQuantifier kind kind' && slot == slot' && renames rename body body'
  | _, _ => false

/-- The premises and goals correspond in order under `rename`. -/
@[expose] def Claim.renames (rename : BindingId → Option BindingId) (library host : Claim) : Bool :=
  library.premises.length == host.premises.length &&
    (library.premises.zip host.premises).all
      (fun (premise, renamed) => InstanceTheorems.renames rename premise.term renamed.term) &&
    InstanceTheorems.renames rename library.goal.term host.goal.term

/-- Where an imported theorem came from: its library module and source units,
and the INSTANCE declarations it passed through, outermost first. -/
structure Origin where
  library : ModuleId
  theoremUnit : Nat
  assumptionUnits : List Nat
  instances : List Site
  deriving Repr

/-- A certified library theorem and its replay in a host. `host` holds the
replayed instance members for the theorem's preceding assumptions and its goal.
They are the library claim with each library constant read at its host
replacement. `substitution` lists each library constant with that replacement. -/
structure Import where
  private mk ::
  obligation : Obligation
  certificate : ExactCertificate obligation
  noHypotheses : obligation.hypotheses = []
  substitution : List (BindingId × BindingId)
  host : Claim
  renamed : Claim.renames (fun id => substitution.lookup id) (libraryClaim obligation) host = true
  origin : Origin

/-- A host claim is exactly the imported one: the same premises in the same order
and the same goal, compared as expanded terms. -/
@[expose] def Import.discharges (imported : Import) (claim : Claim) : Bool :=
  Claim.renames some imported.host claim

inductive Diagnostic where
  | library (error : ProofFrontEnd.Diagnostic)
  /-- The registry already has a module under the library's name. -/
  | duplicateLibrary (id : ModuleId)
  /-- The name is not a theorem of the library. Assumptions are not theorems. -/
  | unknownTheorem (name : Surface.Ident)
  /-- `ASSUME … PROVE` theorems are outside this slice. -/
  | sequentTheorem (name : Surface.Ident)
  | uncertified (name : Surface.Ident)
  | host (error : Resolution.Instances.Diagnostic)
  | unknownInstance (module : ModuleId) (name : Surface.Ident)
  /-- A namespace after the first must be exported by its module. -/
  | privateInstance (module : ModuleId) (name : Surface.Ident)
  | parameterizedInstance (site : Site)
  /-- The last INSTANCE in the path does not instantiate the library. -/
  | wrongTarget (site : Site) (target : ModuleId)
  /-- Each WITH replacement must be a declared constant of the instantiating module,
  and each target a constant. -/
  | nonConstantReplacement (site : Site) (target : BindingId)
  /-- The path does not export a member for this library definition. -/
  | missingMember (site : Site) (home : BindingId)
  | lowering (error : Endpoints.Diagnostic)
  /-- The replayed statement at this library source unit is not the renamed one. -/
  | notRenamed (unit : Nat)
  | missingDefinition (name : Surface.Ident)
  /-- The host claim is not the imported claim. -/
  | claimMismatch
  deriving Repr

private def isConstant (checked : Resolution.Instances.CheckedInstances) (id : BindingId) : Bool :=
  (checked.registry.findBinding id).any fun binding =>
    binding.kind = .constant && binding.slots.isEmpty

/-- The host constant that replaces each library constant at one INSTANCE. -/
private def replacements (checked : Resolution.Instances.CheckedInstances) (plan : InstancePlan) :
    Except Diagnostic (List (BindingId × BindingId)) :=
  plan.substitutions.mapM fun (target, replacement) => do
    let fail := Diagnostic.nonConstantReplacement plan.site target
    let id ← match replacement with
      | .binding id => pure id
      | .expression site (.ref (.operator (.ident _)) [] []) =>
        match (checked.registry.moduleAt site.moduleId).bind (·.referenceAt site.path) with
        | some ⟨id, .application⟩ => pure id
        | _ => throw fail
      | _ => throw fail
    unless isConstant checked target && isConstant checked id do throw fail
    return (target, id)

/-- Follow named nullary INSTANCE namespaces from the host, outermost first. -/
private def instancePath (checked : Resolution.Instances.CheckedInstances) (host : ModuleId) :
    List Surface.Ident → Except Diagnostic (List InstancePlan)
  | [] => pure []
  | name :: rest => do
    let some binding := (checked.registry.moduleAt host).bind (·.bindingAt (.ident name))
      | throw (.unknownInstance host name)
    let .declared site := binding.id | throw (.unknownInstance host name)
    unless binding.kind = .instanceNamespace do throw (.unknownInstance host name)
    let some plan := checked.instanceAt site | throw (.unknownInstance host name)
    unless plan.parameters.isEmpty do throw (.parameterizedInstance site)
    let inner ← instancePath checked plan.target rest
    -- Members of a LOCAL namespace are private to their module.
    if let some next := rest.head? then
      let exported := (checked.registry.moduleAt plan.target).any fun mod =>
        mod.exports.any (·.name == .ident next)
      unless exported do throw (.privateInstance plan.target next)
    return plan :: inner

/-- The generated member for a library definition, innermost INSTANCE first. -/
private def memberFor (plans : List InstancePlan) (home : BindingId) : Except Diagnostic BindingId :=
  plans.reverse.foldlM (init := home) fun current plan =>
    match plan.members.find? (·.home == current) with
    | some member => pure member.id
    | none => throw (.missingMember plan.site current)

/-- Compose the replacements of the path: a library constant is renamed by the
innermost INSTANCE, then by each enclosing one. -/
private def compose (stages : List (List (BindingId × BindingId))) : List (BindingId × BindingId) :=
  match stages.reverse with
  | [] => []
  | innermost :: outer =>
    innermost.filterMap fun (target, first) => do
      let last ← outer.foldlM (init := first) fun current stage => stage.lookup current
      return (target, last)

/-- The name of the projected definition of a library statement. -/
private def statementName (view : StatementView) (unit : Nat) : Option Surface.Ident := do
  let projected ← view.goals.lookup unit
  let .definition (.operator _ (.ident name []) _) ← view.module.units[projected]? | none
  return name

/-- The generated host definition that replays the `index`th statement. Its name
contains a colon, so source cannot write it. -/
private def replayName (index : Nat) : Surface.Ident := s!"replay:{index}"

/-- Append `replay:i == P!…!Q!name` for each statement name, as a nullary
definition of the host, so that each statement is lowered through checked replay
at a host call site. -/
private def withReplays (registry : Registry) (host : ModuleId) (path names : List Surface.Ident) :
    Except Diagnostic Registry := do
  let some head := path.head? | throw (.unknownInstance host "")
  let reference := fun name => Surface.Expr.ref (.operator (.ident head)) []
    ((path.tail ++ [name]).map fun segment => .named (.ident segment) [])
  let definitions := names.zipIdx.map fun (name, index) =>
    Surface.ModuleUnit.definition (.operator .ordinary (.ident (replayName index) []) (reference name))
  let mut found := false
  let mut result := []
  for (id, input) in registry do
    match input with
    | .parsed source imports =>
      if id == host then
        found := true
        result := (id, .parsed { source with units := source.units ++ definitions } imports) :: result
      else result := (id, input) :: result
    | _ => result := (id, input) :: result
  unless found do throw (.unknownInstance host head)
  return result.reverse

/-- The checked import, with the checked host that holds its replay definitions. -/
private def importChecked (library : String) (registry : Registry) (host : ModuleId)
    (path : List Surface.Ident) (name : Surface.Ident) (maxDepth : Nat) :
    Except Diagnostic (Import × Resolution.Instances.CheckedInstances) := do
  let (context, view) ← (prepareWithView library maxDepth).mapError .library
  let libraryId := view.module.name
  if registry.any (·.1 == libraryId) then throw (.duplicateLibrary libraryId)
  let some ⟨obligation, certificate?⟩ :=
      context.checkExact.find? (·.1.name == some name)
    | throw (.unknownTheorem name)
  let some certificate := certificate? | throw (.uncertified name)
  if noHypotheses : obligation.hypotheses.isEmpty then
    let registry := (libraryId, .parsed view.module []) :: registry
    let checked ← (Resolution.Instances.check registry host).mapError .host
    let plans ← instancePath checked host path
    let some last := plans.getLast? | throw (.unknownInstance host "")
    unless last.target == libraryId do throw (.wrongTarget last.site last.target)
    let substitution := compose (← plans.mapM (replacements checked))
    let units := obligation.assumptions.map (·.unit) ++ [obligation.unit]
    let names ← units.mapM fun unit => do
      let some projected := view.goals.lookup unit | throw (.notRenamed unit)
      let _ ← memberFor plans (.declared ⟨libraryId, [.unit projected]⟩)
      let some name := statementName view unit | throw (.notRenamed unit)
      return name
    -- Replay every statement in one host environment, at generated call sites.
    let checked ← (Resolution.Instances.check (← withReplays registry host path names) host)
      |>.mapError .host
    let replayed ← names.zipIdx.mapM fun (_, index) => do
      let some binding := (checked.registry.moduleAt host).bind
          (·.bindingAt (.ident (replayName index)))
        | throw (.missingDefinition (replayName index))
      (DataElab.Instances.lowerState checked noPrimitives maxDepth binding.id).mapError .lowering
    let some goal := replayed.getLast? | throw (.notRenamed obligation.unit)
    let hostClaim : Claim := ⟨replayed.dropLast, goal⟩
    if renamed : Claim.renames (fun id => substitution.lookup id) (libraryClaim obligation) hostClaim then
      return (⟨obligation, certificate, List.isEmpty_iff.mp noHypotheses, substitution, hostClaim,
        renamed, ⟨libraryId, obligation.unit, obligation.assumptions.map (·.unit),
          plans.map (·.site)⟩⟩, checked)
    else
      let failed := (units.zip ((libraryClaim obligation).premises ++ [obligation.goal]) |>.zip
        replayed).find? fun ((_, fact), premise) =>
          !InstanceTheorems.renames (fun id => substitution.lookup id) fact.term premise.term
      throw (.notRenamed ((failed.map (·.1.1)).getD obligation.unit))
  else throw (.sequentTheorem name)

/-- Import the certified theorem `name` of `library` into `host` along the named
INSTANCE path `path`, outermost first. The library is the single standalone
module of the proof profile. The host registry receives its statement view
under the library's module name, so binding identities match the certified
obligation. Each WITH replacement must be a constant. The host replays the
theorem and its preceding assumptions through checked INSTANCE replay, at
generated call sites `P!…!Q!name`, and must obtain exactly the renamed library
statements. -/
def importTheorem (library : String) (registry : Registry) (host : ModuleId)
    (path : List Surface.Ident) (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except Diagnostic Import :=
  Prod.fst <$> importChecked library registry host path name maxDepth

/-- An imported theorem together with a host claim it establishes exactly. -/
structure Discharged where
  private mk ::
  imported : Import
  claim : Claim
  discharged : imported.discharges claim = true

/-- Import `name` as in `importTheorem` and compare it with the host claim whose
premises and goal are the nullary host definitions `premises` and `goal`. -/
def dischargeClaim (library : String) (registry : Registry) (host : ModuleId)
    (path : List Surface.Ident) (name : Surface.Ident) (premises : List Surface.Ident)
    (goal : Surface.Ident) (maxDepth : Nat := 64) : Except Diagnostic Discharged := do
  let (imported, checked) ← importChecked library registry host path name maxDepth
  let definition (name : Surface.Ident) : Except Diagnostic Proposition := do
    let some binding := (checked.registry.moduleAt host).bind (·.bindingAt (.ident name))
      | throw (.missingDefinition name)
    (DataElab.Instances.lowerState checked noPrimitives maxDepth binding.id).mapError .lowering
  let claim : Claim := ⟨← premises.mapM definition, ← definition goal⟩
  if discharged : imported.discharges claim then return ⟨imported, claim, discharged⟩
  else throw .claimMismatch

end

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems
