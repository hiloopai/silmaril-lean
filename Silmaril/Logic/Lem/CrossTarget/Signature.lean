module

public import Silmaril.Logic.Lem.CrossTarget.Source

/-! # Scheme-sensitive comparison of installed Lem primitives and families -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

inductive Profile where
  | value (scheme : Core.Scheme)
  | family (sig : Numeric.FamilyProfile)
  deriving DecidableEq

/-- The two tables are disjoint in a Standard development. -/
def profile (w : World) (k : Key) : Option Profile :=
  match w.lookup k with
  | some c => some (.value c.1)
  | none => (w.familyAt k).map fun f => .family f.profile

/-- A right-nested Core product cannot distinguish a flat triple from
a pair whose second component is itself a pair. -/
def ambiguous {n m} : Numeric.Ty n m → Bool
  | .prod _ (.prod ..) => true
  | .prod a b | .arr a b => ambiguous a || ambiguous b
  | .list a => ambiguous a
  | .named _ _ args => (List.ofFn fun i => ambiguous (args i)).any id
  | _ => false

def Profile.ambiguous : Profile → Bool
  | .value s => CrossTarget.ambiguous (Numeric.Ty.ofCore (k := 0) .param s.body)
  | .family s => CrossTarget.ambiguous s.scheme.body

/-- Availability is separate. An unused branch-private definition need
not be implemented on every backend. -/
def Compatible (a b : Option Profile) : Prop :=
  a.isSome → b.isSome → a = b

instance (a b : Option Profile) : Decidable (Compatible a b) := by
  unfold Compatible
  infer_instance

def checkCompatible (k : Key) (sp : Surface.Span) (a b : Option Profile) :
    Check (PLift (Compatible a b)) :=
  if h : Compatible a b then .ok ⟨h⟩
  else reject sp s!"incompatible HOL4 and Isabelle/HOL signatures for {repr k}"

/-- Ambiguous ordinary schemes require independent grouping evidence
when the targets use different declarations. -/
def Site.SameArity (s : Site) (a b plain : Option Profile) (grouped : Unit → Bool) : Prop :=
  s.on .hol ≠ s.on .isabelle → s.body → a.isSome → b.isSome →
    (plain <|> a).any Profile.ambiguous → s.kind = .ordinary ∧ plain = none ∧ grouped ()

instance (s a b plain grouped) : Decidable (Site.SameArity s a b plain grouped) := by
  unfold Site.SameArity
  infer_instance

/-- Use the source scheme for tuple checks when the class adapters retain it.
The joint checker separately verifies its lowering on both selections.
If both installations are absent, `unused` must recover a paired
typing of the original row. A selected body always needs its own
runtime profile, regardless of that callback. -/
structure Typed (s : Site) (a b : Option Profile) (plain : Option Profile := none)
    (grouped : Unit → Bool := fun _ => false) (unused : Unit → Bool := fun _ => false) : Prop where
  compatible : Compatible a b
  known : s.body → a.isSome ∨ b.isSome ∨ unused ()
  hol : s.body → s.on .hol → a.isSome
  isa : s.body → s.on .isabelle → b.isSome
  tuples : s.SameArity a b plain grouped

def checkTyped (s : Site) (a b : Option Profile) (plain : Option Profile := none)
    (grouped : Unit → Bool := fun _ => false) (unused : Unit → Bool := fun _ => false) :
    Check (PLift (Typed s a b plain grouped unused)) := do
  let compatible ← checkCompatible s.key s.span a b
  let known : PLift (s.body → a.isSome ∨ b.isSome ∨ unused ()) ←
    if h : s.body → a.isSome ∨ b.isSome ∨ unused () then .ok ⟨h⟩
    else reject s.span s!"neither target installs {repr s.key}"
  if h : s.body → s.on .hol → a.isSome then
    if i : s.body → s.on .isabelle → b.isSome then
      if t : s.SameArity a b plain grouped then
        return ⟨⟨compatible.down, known.down, h, i, t⟩⟩
      else reject s.span s!"ambiguous source tuple arity for {repr s.key}"
    else reject s.span s!"Isabelle/HOL did not install {repr s.key}"
  else reject s.span s!"HOL4 did not install {repr s.key}"

/-- Include the actual canonical keys advertised by adapters, including
aliases whose spelling differs from that of the primary. -/
def published : Job → List Key
  | .definition k .. => [k]
  | .claim .. => []
  | .install s _ p => (p.values ++ p.families).map s.key ++ p.aliases.map Prod.snd ++
      p.pendingAliases.map fun (_, x) => s.key x

/-- Evidence for one requested spelling. Carry the key *and* the whole
polymorphic or numerical signature, without selecting a representative size. -/
structure Shared (u v : World) (a b : Namespace) (name : Key) where
  key : Key
  sig : Profile
  hol : a.Resolves name key
  isa : b.Resolves name key
  left : profile u key = some sig
  right : profile v key = some sig

def require (u v : World) (a b : Namespace) (name : Key) (sp : Surface.Span := default) :
    Check (Shared u v a b name) := do
  let ⟨x, hx⟩ ← a.resolve sp name
  let ⟨y, hy⟩ ← b.resolve sp name
  if e : y = x then
    match l : profile u x, r : profile v x with
    | none, _ => reject sp s!"unavailable on HOL4: {repr x}"
    | _, none => reject sp s!"unavailable on Isabelle/HOL: {repr x}"
    | some p, some q =>
      if eq : q = p then return ⟨x, p, hx, e ▸ hy, l, eq ▸ r⟩
      else reject sp s!"incompatible HOL4 and Isabelle/HOL signatures for {repr x}"
  else reject sp s!"{repr name} resolves to {repr x} on HOL4 and {repr y} on Isabelle/HOL"

/-- Common dependencies of a portable term. Each symbol is justified
by the lookup of the *same* permitted source identity in both worlds. -/
structure Binding (u v : World) (keys : Key → Prop) (s : Core.Scheme) where
  key : Key
  allowed : keys key
  hol : u.frag.Const s
  isa : v.frag.Const s
  left : u.lookup key = some ⟨s, hol⟩
  right : v.lookup key = some ⟨s, isa⟩

def dependencies (u v : World) (keys : Key → Prop) : Core.Fragment := ⟨Binding u v keys⟩

def toHOL {u v : World} {keys} : Core.Hom (dependencies u v keys) u.frag := fun _ c => c.hol
def toIsa {u v : World} {keys} : Core.Hom (dependencies u v keys) v.frag := fun _ c => c.isa

end Silmaril.Logic.Lem.CrossTarget
