module

public import Silmaril.Logic.Lem.CrossTarget.Private.Check

/-! # Rechecking an excluded Lem template before its own declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive
open Elaboration CrossTarget
attribute [local instance] Elaboration.instDecidableEqSpan
local instance : DecidableEq Surface.ClaimKind := fun x y => by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-- The next installation is a barrier. Between installations the common
linker can also emit ordinary definitions and claims. Keep the actual
post-job worlds, without replaying these computations in a later world. -/
def ordinary {w v js} : Code w js v → List (Job × World)
  | .done .. | .install .. => []
  | @Code.defn _ _ k ns spec e _ sig b _ _ more =>
    (.definition k ns spec e, w.extend k sig.scheme b.term (Shape.exportKey w ns spec e sig)) :: ordinary more
  | @Code.claim _ _ k ns kind e _ _ more => (.claim k ns kind e, w) :: ordinary more

structure Start where
  scope : Scope
  world : World
  steps : List (Job × World)
  stop : Option Surface.Span

def start (s : Scope) {w v js} (code : Code w js v) : Start :=
  ⟨s, w, ordinary code, js.findSome? fun j => match j with
    | .install _ d _ => some d.span
    | _ => none⟩

/-- Delay rebuilding the lexical scope until the enclosing block is known. -/
def after {w v js} (l : Surface.Span) : Code w js v → List Start
  | .done .. => []
  | @Code.install _ _ s d p _ i _ more =>
    let a : Private.Anchor := ⟨s, d, p, i.world⟩
    let tail := after l more
    if tail.isEmpty && d.span.stop.offset ≤ l.start.offset then [start a.resume more] else tail
  | .claim _ more | .defn _ _ _ _ more => after l more

def starts {t reg w fs out v} (l : Surface.Span) : Files t reg w fs out v → List Start
  | .nil .. => []
  | @Files.cons _ _ _ f _ _ _ _ typed more =>
    if f.filename = l.start.file then
      let xs := after l typed.code
      if xs.isEmpty then [start (fileScope reg w f typed.name) typed.code] else xs
    else starts l more

/-- The kind, canonical owner, signature, frozen source environment and
RHS location must agree with the next ordinary job in this very file. -/
def agrees : Job → Job → Bool
  | .definition k ns spec e, .definition j v sig rhs =>
    decide (k = j ∧ spec = sig ∧ e.span = rhs.span) && sameScope ns v
  | .claim k ns kind e, .claim j v other rhs =>
    decide (k = j ∧ e.span = rhs.span) && decide (kind = other) && sameScope ns v
  | _, _ => false

inductive Walk (t : Surface.Target) (l : Surface.Span) :
    Scope → World → List (Job × World) → Scope → World → Prop where
  | here {s w js d xs} : s.remaining = d :: xs → d.span = l → Walk t l s w js s w
  | enter {s w js loc x body xs u v} : s.remaining = ⟨loc, .moduleDef x body⟩ :: xs →
      Walk t l (s.enter x.val body) w js u v → Walk t l s w js u v
  | lexical {s mid w js d xs u v} : s.remaining = d :: xs → Action t s d.val mid [] → mid.path = s.path →
      Walk t l mid w js u v → Walk t l s w js u v
  | job {s mid w j a b js d xs u v} : s.remaining = d :: xs → Action t s d.val mid [j] → mid.path = s.path →
      agrees j a → Walk t l mid b js u v → Walk t l s w ((a, b) :: js) u v

variable {ss : Sources} {t : Surface.Target}

/-- The start comes from this very development. A lexical walk can never
pass another adapter job. In particular it cannot import a later factory. -/
structure Site (d : Spine t ss) (path : Key) (l : Surface.Span) where
  first : Start
  origin : first ∈ starts l d.development.files
  before : first.stop.all (fun next => l.stop.offset ≤ next.start.offset)
  unique : (atSpan d.source.inputs l).length = 1
  scope : Scope
  owner : scope.path = path
  world : World
  reached : Walk t l first.scope first.world first.steps scope world
  rules : world.rules = some d.policy
  types : world.types = d.types

end Silmaril.Logic.Lem.Directives.Inactive

namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration

/-- Interpret the original closed RHS at the use's type arguments.
Only its result carrier needs transport after type substitution. -/
def instanceValue {F : Fragment} {T : TypeModel} {n} (M : Model F) (r : Ref F n)
    (b : Body F r.scheme) (δ : TyEnv n) : Val δ r.type :=
  cast (congrArg HOL.Pointed.carrier (r.scheme.body.denote_subst r.args δ).symm)
    (b.value M (fun i => (r.args i).denote δ))

end Silmaril.Logic.Lem.Directives.Linker
