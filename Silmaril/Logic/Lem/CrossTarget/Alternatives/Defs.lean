module

public import Silmaril.Logic.Lem.CrossTarget.Signature
public import Silmaril.Logic.Lem.CrossTarget.Spine

/-! # Ordinary alternatives for a backend outside the two selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

/-- Retain exactly the pre-installation world and the original specification
job. A later import, instance or binding cannot justify the recheck. -/
structure SpecSite where
  before : World
  scope : Scope
  span : Surface.Span
  name : Surface.Name
  alias? : Option String
  spec : Surface.Scheme
  publication : Publication

def SpecSite.key (a : SpecSite) := a.scope.key a.name.val

def SpecSite.job (a : SpecSite) := Job.install a.scope ⟨a.span, .spec a.name a.alias? a.spec⟩ a.publication

/-- A fresh primary and a fresh ASCII spelling cannot accidentally
resolve to an opened module when checking before the specification. -/
def SpecSite.fresh (a : SpecSite) : Bool :=
  (a.before.lookup a.key).isNone &&
    (a.name.val :: a.alias?.toList).all fun x => (a.scope.visible.values.lookup x).isNone

def codeSpecs {w v : World} {js : List Job} : Code w js v → List SpecSite
  | .done .. => []
  | @Code.install _ _ s d p _ _ _ rest =>
    match d with
    | ⟨l, .spec x ascii ty⟩ => ⟨w, s, l, x, ascii, ty, p⟩ :: codeSpecs rest
    | _ => codeSpecs rest
  | .claim _ rest | .defn _ _ _ _ rest => codeSpecs rest

def fileSpecs {t reg w fs out v} : Files t reg w fs out v → List SpecSite
  | .nil .. => []
  | .cons f tail => codeSpecs f.code ++ fileSpecs tail

attribute [local instance] Elaboration.instDecidableEqSpan

/-- Require a unique occurrence. The checker never infers source identity
from equality of coordinates alone. -/
def atSpan (inputs : List Surface.File) (l : Surface.Span) :=
  (declarations inputs).filter fun p => decide (p.2.span = l)

variable {ss : Sources} {t : Surface.Target}

namespace Spine

/-- The inactive alternative immediately follows a live specification.
The actual RHS must lower at that plain type in the preceding world. -/
structure OtherBody (d : Spine t ss) (k : Key) (l : Surface.Span) (rhs : Surface.Expr) where
  site : SpecSite
  origin : site ∈ fileSpecs d.development.files
  owner : site.key = k
  publishes : site.name.val ∈ site.publication.values
  fresh : site.fresh
  unique : (atSpan d.source.inputs l).length = 1
  adjacent : (site.scope.remaining[1]?).map (·.span) = some l
  sig : Signature
  typed : SpecifiesIn site.scope.visible site.spec sig
  unambiguous : TupleShape.clear sig.result
  checked : Checked site.before site.scope.visible sig.params [] Fin.elim0 rhs.val sig.result
  installed : profile d.development.world k = some (.value sig.scheme)

end Spine

abbrev OtherBody (d : Standard.Linked t ss) := Spine.OtherBody (Spine.standard d)

end Silmaril.Logic.Lem.CrossTarget
