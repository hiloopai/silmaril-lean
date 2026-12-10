module

public import Silmaril.Logic.HOL4.FromLem.Names.Thms
public import Silmaril.Logic.HOL4.FromLem.Thms
public import Silmaril.Logic.Lem.Elaboration.World.Defs

@[expose] public section

/-! # HOL4 identities requested by Lem directives

A direct representation names an existing kernel constant. A rename
requests an exact spelling for a local definition. Only automatically
generated names may be freshened. -/

namespace Silmaril.Logic.HOL4.FromLem.Mapping

open Lem Elaboration

inductive Origin where
  | imported
  | renamed
  | generated
  deriving DecidableEq, Repr

structure Route where
  source : Key
  target : QName
  origin : Origin
  deriving DecidableEq, Repr

/-- A conservative spelling profile. Keyword and ancestry checks are
still responsibilities of the backend invoking the HOL4 parser. -/
def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun x => x.isAlphanum || x == '_' || x == '\'')

def allowed (q : QName) : Bool :=
  identifier q.thy && identifier q.name && decide q.external

/-- This profile never guesses a theory from a bare name. -/
def qualified (text : String) : Option QName := do
  let cs := text.toList
  let t := cs.takeWhile (· != '$')
  let '$' :: n := cs.drop t.length | none
  let q : QName := ⟨String.ofList t, String.ofList n⟩
  guard (allowed q)
  return q

/-- Reject ambiguous source and target names even across different
origins. This policy deliberately excludes shared external aliases. -/
def Valid (rs : List Route) : Prop :=
  (rs.map Route.source).Nodup ∧ (rs.map Route.target).Nodup ∧
    ∀ r ∈ rs, r.source ≠ [] ∧ allowed r.target = true

instance (rs : List Route) : Decidable (Valid rs) := by unfold Valid; infer_instance

abbrev Plan := {rs : List Route // Valid rs}

def Fixed (thy : String) (occupied : List QName) (r : Route) : Prop :=
  (r.origin = .imported ∧ r.target ∈ occupied) ∨
    (r.origin = .renamed ∧ r.target.thy = thy ∧ r.target ∉ occupied)

instance (thy : String) (occupied : List QName) (r : Route) : Decidable (Fixed thy occupied r) :=
  by unfold Fixed; infer_instance

def locals (thy : String) (h : thy ≠ "min") (used : List QName) (pending : List (Key × String)) :
    Fin pending.length → Route :=
  let names := Names.allocate thy h used (fun i => (pending.get i).2)
  fun i => ⟨(pending.get i).1, names.key i, .generated⟩

/-- A successful plan keeps each explicit directive and appends exactly
one fresh local per outstanding source key, in order. -/
def Planned (thy : String) (occupied : List QName) (fixed : List Route)
    (pending : List (Key × String)) (p : Plan) : Prop :=
  (∀ r ∈ fixed, Fixed thy occupied r) ∧
    ∃ h, p.val = fixed ++ List.ofFn (locals thy h (occupied ++ fixed.map Route.target) pending)

/-- Hold all fixed names aside before allocating the remaining locals.
The caller supplies every occupied key from the target snapshot. -/
def plan (thy : String) (occupied : List QName) (fixed : List Route)
    (pending : List (Key × String)) : Option {p // Planned thy occupied fixed pending p} :=
  if h : thy ≠ "min" then
    let rs := fixed ++ List.ofFn (locals thy h (occupied ++ fixed.map Route.target) pending)
    if ok : (∀ r ∈ fixed, Fixed thy occupied r) ∧ Valid rs then
      some ⟨⟨rs, ok.2⟩, ok.1, h, rfl⟩
    else none
  else none

end Silmaril.Logic.HOL4.FromLem.Mapping
