module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Read
public import Silmaril.Logic.Lem.Pattern.Source.Standard

/-! # Reading ordered cases and vector positions in the same linked expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed
open Core Elaboration Numeric.Source.Meaning

variable {r : Rules} {D T : TypeModel} {fs : List Surface.File}

/-- A declaration can use an earlier world of the same development. -/
structure WorldAt (r : Rules) (D : TypeModel) where
  world : World
  rules_eq : world.rules = some r
  types_eq : world.types = D

def finalWorld (b : DevelopmentWith r D fs) : WorldAt r D :=
  ⟨b.world, b.files.extension.rules_eq, b.files.extension.types_eq⟩

/-- The hooks propose arm terms. Each child still needs its own tree. -/
structure InputsAt (b : WorldAt r D) (T : TypeModel) where
  vectors : Numeric.Adapter.Operations T b.world r
  patterns : Pattern.Linker.Profile
  imports : Pattern.Linker.Imports b.world.frame
  views : patterns.Evidence b.world.frame
  included : (Pattern.Linker.rulesWith patterns r.target D).Included r
  hooks : Hooks (some r) D

abbrev Inputs (b : DevelopmentWith r D fs) (T : TypeModel) := InputsAt (finalWorld b) T

section Local
variable {b : WorldAt r D} (i : InputsAt b T) (ps : List String) (ns : Namespace)

def embed : Hom Numeric.Vector.fragment b.world.frag :=
  letI := Numeric.Vector.types T
  i.vectors.vec.hom

abbrev resolver := i.patterns.resolver i.views i.imports ns ps

def forms : Forms ps := (Pattern.Source.Form (resolver i ps ns)).sum (Closed ps)

def code : Handler (forms i ps ns) (Site.Code b.world.frag) :=
  Handler.sum (Pattern.Source.code (R := resolver i ps ns)
    (b.world.listsIncludes b.rules_eq rfl)) (Vectors.code (embed i))

def ready : Condition (forms i ps ns) b.world.frag :=
  Condition.sum (Pattern.Source.strict (R := resolver i ps ns)) (Vectors.ready (w := b.world) (ps := ps))

/-- A constructor can leave a payload type undetermined until a later
arm is checked. Only the scrutinee is requested without a type hint.
All arms still use their original scopes and the supplied result type. -/
def patternInput (go : Recur b.world ns ps) (q : Site ps) : Pattern.Expression.Lower b.world.frag ps.length :=
  let plain := Pattern.Linker.lower go
  match q.node with
  | .cases (some _) rows => fun l src hint =>
    match plain l src hint, hint with
    | .error _, none =>
      Pattern.Linker.withInput (resolver i ps ns) go l none src rows src.span (some q.type)
        (fun a _ u _ _ => .ok ⟨a, u⟩)
    | result, _ => result
  | _ => plain

def proposer (fuel : Nat) : Proposer b.world (code i ps ns) (ready i ps ns) :=
  let hr := b.rules_eq
  let go := synthUsing b.world (i.hooks.runGroup b.world hr b.types_eq) ns ps fuel
  let pat := fun q => Pattern.Source.propose (resolver i ps ns) (b.world.listsIncludes hr rfl)
    (patternInput i ps ns go q) q
  Proposer.sum pat (Vectors.proposer (embed i))

end Local

variable {b : DevelopmentWith r D fs} (i : Inputs b T)

abbrev Certificate (path : Key) (sig : Elaboration.Signature) :=
  Definition b path sig (code i sig.params) (ready i sig.params)

def public? (path : Key) (sig : Elaboration.Signature) (fuel := 256) :
    Option (Certificate i path sig) :=
  definition? b path sig _ _ (fun ns => (proposer i sig.params ns fuel).step) fuel

/-- Recover the installed copies and Standard dispatch at a specific world. -/
def standardWith {target : Surface.Target} (p : Standard.Prepared target)
    (inc : Component p.rules r p.types) (site : WorldAt r p.types) : InputsAt site p.types :=
  let hr := site.rules_eq
  let hd := site.types_eq
  let v := cast (congrArg (Component (Numeric.Adapter.rules target p.types) r) p.vectors.symm)
    (p.numericPart.trans inc)
  let lib := p.patternImports inc site.world hr hd
  let eq : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns target p.types).target := rfl
  let casesPart := p.casePart (p.syntaxPart (p.expressionPart.trans inc))
  have casesRule : (Pattern.Linker.rulesWith p.patterns r.target p.types).Included r := by
    rw [← inc.rules.1]; exact ((Component.right eq).trans casesPart).rules
  ⟨Numeric.Adapter.operations v hr (hd.trans p.vectors.symm), p.patterns, lib.1, lib.2,
    casesRule, p.adapter r inc⟩

abbrev standardAt {target : Surface.Target} (p : Standard.Prepared target) (site : WorldAt p.rules p.types) :=
  standardWith p (.refl _) site

def standard {target : Surface.Target} {ss : Sources} (d : Standard.Linked target ss) :
    Inputs d.development d.prepared.types :=
  standardAt d.prepared (finalWorld d.development)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed
