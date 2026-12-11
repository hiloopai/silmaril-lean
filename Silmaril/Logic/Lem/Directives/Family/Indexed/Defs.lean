module

public import Silmaril.Logic.Lem.Directives.Family.Defs
public import Silmaril.Logic.Lem.Directives.Inactive.TypeRep.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Sized.Headers
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Determination
public import Silmaril.Logic.Lem.Elaboration.Shape.Family

/-! # Explicit families with size parameters and hidden class arguments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Indexed
open Core Elaboration
open Numeric.Adapter (Determined)
open Numeric.Adapter.Constrained (Site)
open Indreln.Source.Sized (domains)

/-- The preceding world supplies both the visible scheme and the implementation.
A hidden prefix must come from the class inventory, never from stripping arrows by count. -/
inductive Origin {w : World} (i : Site w) (ns : Namespace) (p : Surface.Path) (k : Key) where
  | global (e : Entry (Classes.source w.frag)) :
      w.familyAt k = none → (i.inventory ns).context.methods.lookup k = none →
      (i.inventory ns).context.preferred k = k →
      Classes.Adapter.Exposes w (i.inventory ns).context k e →
      (Classes.Link.tagged e || plain ns p k e.1) → Origin i ns p k
  | sized (f : Numeric.Family w.frag) :
      w.lookup k = none → w.familyAt k = some f → i.table.lookup k = none →
      Numeric.Adapter.Constrained.marked ns k = false →
      Shape.familyNotes w.rules w.notes k = [] → Origin i ns p k
  | mixed (q : Numeric.Adapter.Constrained.Signature) (f : Hom q.lower.scheme.fragment w.frag) :
      w.lookup k = none → i.table.lookup k = some q →
      w.familyAt k = some (Numeric.Adapter.Constrained.family q f) → Origin i ns p k

variable {w : World} {i : Site w} {ns : Namespace} {p : Surface.Path} {k : Key}

def Origin.profile : Origin i ns p k → Numeric.FamilyProfile
  | .global e .. => ⟨e.1.arity, 0, [], Numeric.Ty.ofCore .param e.1.body⟩
  | .sized f .. => f.profile
  | .mixed q .. => q.plain.profile

def Origin.symbol (o : Origin i ns p k) (μ : Numeric.Assignment o.profile.lengths)
    (ok : Numeric.Satisfies o.profile.scheme.ranges μ) :
    Classes.Symbol w.frag ⟨o.profile.arity, o.profile.scheme.body.erase μ⟩ :=
  match o with
  | .global e .. => (congrArg (Scheme.mk _) (Numeric.Ty.erase_rigid e.1.body μ)).symm ▸ e.2
  | .sized f .. => .plain (f.symbol μ ok)
  | .mixed q f .. => .qualified (q.instanceAt μ) (Numeric.Adapter.Constrained.symbol q f μ ok)

variable {n m b : Nat}

def result : Numeric.Ty n b → Numeric.Ty n b
  | .arr _ t => result t
  | t => t

/-- The header binds rigid parameters and has no range assumptions.
The result must determine both substitutions and admit *every* header size. -/
structure Member (i : Site w) (ns : Namespace) (p : Surface.Path) (carrier : Numeric.Ty n b) where
  key : Key
  address : Linker.Address ns .function p key
  available : ns.unavailableAt key = none
  origin : Origin i ns p key
  fit : Determined origin.profile.scheme [] (result origin.profile.scheme.body) carrier

namespace Member
variable {a : Numeric.Ty n b} (u : Member i ns p a) (ν : Numeric.Assignment b) (σ : Fin n → Ty m)

abbrev sizes := fun j => (u.fit.sizes j).eval ν
abbrev types := fun j => ((u.fit.types j).erase ν).subst σ
abbrev args := domains u.origin.profile.scheme.body

def fields : Ctx m u.args.length :=
  fun j => ((u.args.get j).erase (u.sizes ν)).subst (u.types ν σ)

def ref : Ref (Classes.source w.frag) m :=
  ⟨_, u.origin.symbol (u.sizes ν) (u.fit.admitted ν (by simp [Numeric.Satisfies])), u.types ν σ⟩

end Member

/-- Registrations without a named case function. The visible fields
and any class requirements belong to the header's own lexical cut. -/
structure Registration (t : Surface.Target) (i : Site w) (ns : Namespace) (d : Surface.DeclNode) where
  targets : Surface.Targets
  exhaustive : Bool
  subject : Surface.Path
  formals : List Surface.Param
  paths : List Surface.Path
  source : d = .directive (.patternMatch targets exhaustive subject formals paths none)
  selected : Elaboration.selected t targets
  key : Key
  address : Linker.Address ns .ty subject key
  distinct : (Numeric.Source.partition formals).types.Nodup ∧ (Numeric.Source.partition formals).sizes.Nodup
  carrier : (Numeric.Source.partition formals).Ty
  formed : Numeric.Source.TypeIn ns (Numeric.Source.partition formals) (Inactive.TypeRep.subject subject formals) carrier
  members : (j : Fin paths.length) → Member i ns (paths.get j) carrier
  unique : (List.ofFn fun j => (members j).key).Nodup

namespace Registration
variable {t d} (q : Registration t i ns d)

abbrev params := Numeric.Source.partition q.formals

def layout (ν : Numeric.Assignment q.params.sizes.length) (σ : Fin q.params.types.length → Ty m) :
    Layout m q.paths.length :=
  ⟨(q.carrier.erase ν).subst σ, q.exhaustive, fun j => (q.members j).args.length,
    fun j => (q.members j).fields ν σ⟩

def signatures : List (Key × Nat) :=
  List.ofFn fun j => ((q.members j).key, (q.members j).args.length)

end Registration
end Silmaril.Logic.Lem.Directives.Family.Indexed
