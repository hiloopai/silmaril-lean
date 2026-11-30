module

public import Silmaril.Semantics.CallComponent.Defs
public import Std.Data.HashSet.Lemmas

@[expose] public section

namespace Silmaril.Semantics.CallComponent

/-- One named wildcard for an outside open site. The destination is any member. -/
structure OpenIngress where
  name : String
  fromSite : String × String
  deriving Repr

structure CompactCut where
  component : Component String String
  openIngress : List OpenIngress
  deriving Repr

namespace CompactCut

abbrev SiteKey := String × String
variable {α : Type}

def fresh [BEq α] [Hashable α] (seen : Std.HashSet α) : List α → Bool
  | [] => true
  | key :: rest => if seen.contains key then false else fresh (seen.insert key) rest

def distinct [BEq α] [Hashable α] (keys : List α) : Bool := fresh ∅ keys

def subset [BEq α] [Hashable α] (left right : List α) : Bool :=
  let index := Std.HashSet.ofList right
  left.all index.contains

def sameKeys [BEq α] [Hashable α] (left right : List α) : Bool :=
  subset left right && subset right left

def expectedEntries {Kind : Type} (members : List String)
    (g : Graph String String Kind) : List (SiteKey × String) :=
  let index := Std.HashSet.ofList members
  g.sites.flatMap fun row =>
    if index.contains row.origin.caller then [] else
      (row.targets.filter index.contains).map fun dst => (row.origin.key, dst)

def expectedImports {Kind : Type} (members : List String)
    (g : Graph String String Kind) : List (SiteKey × Option String) :=
  let index := Std.HashSet.ofList members
  g.sites.flatMap fun row =>
    if index.contains row.origin.caller then
      let listed := (row.targets.filter (!index.contains ·)).map fun dst => (row.origin.key, some dst)
      if row.openTargets then (row.origin.key, none) :: listed else listed
    else []

def expectedOpenIngress {Kind : Type} (members : List String)
    (g : Graph String String Kind) : List SiteKey :=
  if members.isEmpty then [] else
    let index := Std.HashSet.ofList members
    (g.sites.filter fun row => !index.contains row.origin.caller && row.openTargets).map
      (·.origin.key)

def entryKeys (c : CompactCut) : List (SiteKey × String) :=
  c.component.entries.filterMap fun port => port.fromSite.map fun site => (site, port.target)

def importKeys (c : CompactCut) : List (SiteKey × Option String) :=
  c.component.imports.map fun port => (port.fromSite, port.target)

def ingressKeys (c : CompactCut) : List SiteKey :=
  c.openIngress.map (·.fromSite)

def names (c : CompactCut) : List String :=
  c.component.entries.map (·.name) ++ c.component.imports.map (·.name) ++ c.openIngress.map (·.name)

def entryTargets (c : CompactCut) : List String := c.component.entries.map (·.target)

/-- Exact listed ports remain mandatory, including the listed targets of open sites. -/
structure Valid {Kind : Type} (c : CompactCut) (g : Graph String String Kind) : Prop where
  graph : g.Valid
  members : c.component.members.Nodup
  knownMembers : c.component.members ⊆ g.nodes
  names : c.names.Nodup
  entryTargets : c.entryTargets ⊆ c.component.members
  entries : ∀ key, key ∈ c.entryKeys ↔ key ∈ expectedEntries c.component.members g
  imports : ∀ key, key ∈ c.importKeys ↔ key ∈ expectedImports c.component.members g
  ingress : ∀ key, key ∈ c.ingressKeys ↔ key ∈ expectedOpenIngress c.component.members g
  uniqueIngress : c.ingressKeys.Nodup

def check {Kind : Type} (c : CompactCut) (g : Graph String String Kind) : Bool :=
  distinct g.nodes && distinct (g.sites.map (·.origin.key)) &&
  subset (g.sites.map (·.origin.caller)) g.nodes &&
  distinct c.component.members && subset c.component.members g.nodes &&
  distinct c.names && subset c.entryTargets c.component.members &&
  sameKeys c.entryKeys (expectedEntries c.component.members g) &&
  sameKeys c.importKeys (expectedImports c.component.members g) &&
  sameKeys c.ingressKeys (expectedOpenIngress c.component.members g) && distinct c.ingressKeys

end CompactCut
end Silmaril.Semantics.CallComponent
