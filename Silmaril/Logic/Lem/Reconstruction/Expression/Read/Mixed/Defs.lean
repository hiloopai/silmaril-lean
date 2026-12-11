module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Read
public import Silmaril.Logic.Lem.Pattern.Source.Standard

/-! # Reading ordered cases and vector positions in the same linked expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed
open Core Elaboration Numeric.Source.Meaning

variable {r : Rules} {D T : TypeModel} {fs : List Surface.File}

/-- The installed primitive copies and pattern views of a complete
link. The hooks only propose terms for the arms of a case. -/
structure Inputs (b : DevelopmentWith r D fs) (T : TypeModel) where
  vectors : Numeric.Adapter.Operations T b.world r
  patterns : Pattern.Linker.Profile
  imports : Pattern.Linker.Imports b.world.frame
  views : patterns.Evidence b.world.frame
  included : (Pattern.Linker.rulesWith patterns r.target D).Included r
  hooks : Hooks (some r) D

variable {b : DevelopmentWith r D fs} (i : Inputs b T) (ps : List String) (ns : Namespace)

def embed : Hom Numeric.Vector.fragment b.world.frag :=
  letI := Numeric.Vector.types T
  i.vectors.vec.hom

abbrev resolver := i.patterns.resolver i.views i.imports ns ps

def forms : Forms ps := (Pattern.Source.Form (resolver i ps ns)).sum (Closed ps)

def code : Handler (forms i ps ns) (Site.Code b.world.frag) :=
  Handler.sum (Pattern.Source.code (R := resolver i ps ns)
    (b.world.listsIncludes b.files.extension.rules_eq rfl)) (Vectors.code (embed i))

def ready : Condition (forms i ps ns) b.world.frag :=
  Condition.sum (Pattern.Source.strict (R := resolver i ps ns)) (Vectors.ready (w := b.world) (ps := ps))

def proposer (fuel : Nat) : Proposer b.world (code i ps ns) (ready i ps ns) :=
  let hr := b.files.extension.rules_eq
  let hd := b.files.extension.types_eq
  let go := Pattern.Linker.lower (synthUsing b.world (i.hooks.runGroup b.world hr hd) ns ps fuel)
  let pat := Pattern.Source.propose (resolver i ps ns) (b.world.listsIncludes hr rfl) go
  pat.sum (Vectors.proposer (embed i))

abbrev Certificate (path : Key) (sig : Elaboration.Signature) :=
  Definition b path sig (code i sig.params) (ready i sig.params)

def public? (path : Key) (sig : Elaboration.Signature) (fuel := 256) :
    Option (Certificate i path sig) :=
  definition? b path sig _ _ (fun ns => (proposer i sig.params ns fuel).step) fuel

/-- Recover both profiles in the final world, including every import
and the Standard dispatch fallbacks used inside a pattern arm. -/
def standard {target : Surface.Target} {ss : Sources} (d : Standard.Linked target ss) :
    Inputs d.development d.prepared.types :=
  let p := d.prepared
  let hr := d.development.files.extension.rules_eq
  let hd := d.development.files.extension.types_eq
  let v := cast (congrArg (Component (Numeric.Adapter.rules target p.types) p.rules) p.vectors.symm) p.numericPart
  let lib := p.patternImports (.refl _) d.development.world hr hd
  let eq : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns target p.types).target := rfl
  let casesPart := p.casePart (p.syntaxPart p.expressionPart)
  ⟨Numeric.Adapter.operations v hr (hd.trans p.vectors.symm), p.patterns, lib.1, lib.2,
    ((Component.right eq).trans casesPart).rules, p.hooks⟩

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed
