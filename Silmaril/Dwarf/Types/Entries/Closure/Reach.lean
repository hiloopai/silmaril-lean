module

public import Silmaril.Dwarf.Types.Entries.Defs

/-! # Type reachability in a finite catalog of linked DIEs -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Entries.Closure

open Info (Target Catalog)

/-- Include a type's own link and the links of its storage children. Nested
type declarations introduce names, never extra instance storage. -/
def sources (d : Target) : List Target :=
  d :: (children d).filter fun x => [0x0d, 0x1c, 0x21].contains x.die.tag

/-- A graph edge denotes unique resolution of an actual DW_AT_type. -/
def Edge (cat : Catalog) (d x : Target) : Prop :=
  ∃ s ∈ sources d, ∃ a ref, s.die.attribute 0x49 = some a ∧ a.reference? = some ref ∧
    Info.Resolved cat s.owner.header.id ref x

/-- Unbounded paths, including arbitrarily many trips around a pointer cycle. -/
inductive Reach (cat : Catalog) (roots : List Target) : Target → Prop
  | root {d} (h : d ∈ roots) : Reach cat roots d
  | step {d x} (h : Reach cat roots d) (e : Edge cat d x) : Reach cat roots x

def catalogEntries (cat : Catalog) : List Target :=
  cat.units.flatMap fun u => u.entries.map (Target.mk u)

/-- Discovery uses only resolved edges. Extraction separately rejects *any*
present reference that failed resolution, including an optional pointer target. -/
def referent? (cat : Catalog) (d : Target) : Option Target := do
  let a ← d.die.attribute 0x49
  let ref ← a.reference?
  (cat.resolve d.owner.header.id ref).toOption

def links (cat : Catalog) (d : Target) : List Target :=
  (sources d).filterMap (referent? cat)

/-- Pointer size does not depend on the layout of its referent. -/
def needs (cat : Catalog) (d : Target) : List Target :=
  if d.die.tag == 0x0f then [] else links cat d

/-- Expand each catalog occurrence at most once. Pending links remain active
until found, including back edges and forward references across units. -/
def expand (cat : Catalog) : Nat → List Target → List Target → List Target
  | 0, _, _ => []
  | n + 1, pool, active =>
    match active.find? (fun x => decide (x ∈ pool)) with
    | none => []
    | some d => d :: expand cat n (pool.erase d) (links cat d ++ active)

def discover (cat : Catalog) (roots : List Target) : List Target :=
  let pool := catalogEntries cat
  expand cat pool.length pool roots

/-- A storage order exists if a natural-number rank decreases on all
size dependencies. No such condition is imposed on pointer targets. -/
def Ranked (cat : Catalog) (ds : List Target) (rank : Target → Nat) : Prop :=
  ∀ d ∈ ds, ∀ x ∈ needs cat d, rank x < rank d

/-- Choose a type whose storage dependencies have already been scheduled. -/
def schedule (cat : Catalog) : Nat → List Target → Option (List Target)
  | 0, todo => if todo.isEmpty then some [] else none
  | n + 1, todo =>
    if todo.isEmpty then some [] else do
      let d ← todo.find? (fun x => decide (∀ y ∈ needs cat x, y ∉ todo))
      return d :: (← schedule cat n (todo.erase d))

end Silmaril.Dwarf.Types.Entries.Closure
