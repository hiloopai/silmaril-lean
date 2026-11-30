module

public import Silmaril.Logic.Fragments.Institution.Defs

/-! # Datetime signatures and observations

The coordinate types are fixed throughout an institution. A profile supplies its instant, local
reading and offset types and the interpretation at each admitted zone reference. See the datetime
architecture contract for the obligations of a bounded zone-data adapter.
-/

@[expose] public section

namespace Silmaril.Logic.Datetime

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

/-- Zone query capability and the exact set of installed named-zone keys. Alias lookup belongs
    to the profile adapter. -/
structure Signature where
  zoneOps : Bool
  installedKeys : Set String

abbrev Signature.ZoneEnabled (S : Signature) : Prop := S.zoneOps = true

abbrev Signature.InstalledKey (S : Signature) := {key : String // key ∈ S.installedKeys}

/-- A signature inclusion preserves zone capability and the spelling of each installed key. -/
structure Signature.Hom (S T : Signature) : Type where
  zoneEnabled : S.ZoneEnabled → T.ZoneEnabled
  keys : S.installedKeys ⊆ T.installedKeys

instance : Category Signature where
  Hom := Signature.Hom
  id _ := ⟨id, fun _ h => h⟩
  comp f g := ⟨g.zoneEnabled ∘ f.zoneEnabled, fun _ h => g.keys (f.keys h)⟩

/-- UTC, explicit fixed offsets and installed names are different reference forms, even when
    their interpretations agree. -/
inductive ZoneRef (S : Signature) (Offset : Type) where
  | utc
  | fixed (offset : Offset)
  | named (key : S.InstalledKey)

variable {S T : Signature} {Instant Local Offset : Type}

def ZoneRef.map (f : S ⟶ T) : ZoneRef S Offset → ZoneRef T Offset
  | .utc => .utc
  | .fixed offset => .fixed offset
  | .named key => .named ⟨key.val, f.keys key.property⟩

/-- An admitted instant may still yield no reading. Local completeness records where the
    observed inverse fiber exhausts the possibilities in the adapter's reference semantics.
    The adapter supplies and justifies that evidence for its chosen profile. -/
structure ZoneSemantics (Instant Local : Type) where
  instantCovered : Set Instant
  localAt : Instant → Option Local
  localComplete : Set Local
  covered_of_localAt {instant : Instant} {wall : Local} :
    localAt instant = some wall → instant ∈ instantCovered

/-- All matching instants observed by the partial forward interpretation. -/
def ZoneSemantics.candidates (Z : ZoneSemantics Instant Local) (wall : Local) : Set Instant :=
  {instant | Z.localAt instant = some wall}

/-- A must claim requires a witness as well as a bound on every observed candidate.
    Pair it with `localComplete` to make a claim about the full reference fiber. -/
def ZoneSemantics.MustResolve (Z : ZoneSemantics Instant Local) (wall : Local)
    (allowed : Set Instant) : Prop :=
  (Z.candidates wall).Nonempty ∧ Z.candidates wall ⊆ allowed

/-- A profile supplies semantics for each zone reference when zone queries are supported. -/
structure Model (S : Signature) (Instant Local Offset : Type) where
  zone : S.ZoneEnabled → ZoneRef S Offset → ZoneSemantics Instant Local

/-- A reduct uses the same interpretation for each source reference, including its coverage. -/
def Model.reduct (f : S ⟶ T) (M : Model T Instant Local Offset) : Model S Instant Local Offset :=
  ⟨fun enabled zone => M.zone (f.zoneEnabled enabled) (zone.map f)⟩

inductive Observation (Instant Local : Type) where
  | instantCovered (instant : Instant)
  | localComplete (wall : Local)
  | localAtEq (instant : Instant) (result : Option Local)
  | candidatesEq (wall : Local) (expected : Set Instant)
  | mayResolve (wall : Local) (instant : Instant)
  | mustResolve (wall : Local) (allowed : Set Instant)

/-- Ground observations compare typed coordinates and sets of candidates. -/
def Observation.Holds (Z : ZoneSemantics Instant Local) : Observation Instant Local → Prop
  | .instantCovered instant => instant ∈ Z.instantCovered
  | .localComplete wall => wall ∈ Z.localComplete
  | .localAtEq instant result => Z.localAt instant = result
  | .candidatesEq wall expected => Z.candidates wall = expected
  | .mayResolve wall instant => instant ∈ Z.candidates wall
  | .mustResolve wall allowed => Z.MustResolve wall allowed

structure Atom (S : Signature) (Instant Local Offset : Type) where
  enabled : S.ZoneEnabled
  zone : ZoneRef S Offset
  observation : Observation Instant Local

def Atom.map (f : S ⟶ T) (a : Atom S Instant Local Offset) : Atom T Instant Local Offset :=
  ⟨f.zoneEnabled a.enabled, a.zone.map f, a.observation⟩

def Atom.Holds (M : Model S Instant Local Offset) (a : Atom S Instant Local Offset) : Prop :=
  a.observation.Holds (M.zone a.enabled a.zone)

def atomRoom (Instant Local Offset : Type) (S : Signature) : Room.{0, 0, 0} :=
  ⟨Atom S Instant Local Offset, Cat.of (Discrete (Model S Instant Local Offset)),
    fun M a => a.Holds M.as⟩

def atomCorridor (Instant Local Offset : Type) (f : S ⟶ T) :
    atomRoom Instant Local Offset S ⟶ atomRoom Instant Local Offset T :=
  ⟨Atom.map f, Discrete.functor fun M => Discrete.mk (M.reduct f), fun _ _ => Iff.rfl⟩

abbrev Sentence (S : Signature) (Instant Local Offset : Type) := ConjNeg (Atom S Instant Local Offset)

def room (Instant Local Offset : Type) (S : Signature) : Room.{0, 0, 0} :=
  conjunctionNegation.room (atomRoom Instant Local Offset S)

def corridor (Instant Local Offset : Type) (f : S ⟶ T) :
    room Instant Local Offset S ⟶ room Instant Local Offset T :=
  conjunctionNegation.corridor (atomCorridor Instant Local Offset f)

end Silmaril.Logic.Datetime
