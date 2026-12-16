module

public import Silmaril.Dwarf.Info.Links
public import Silmaril.Dwarf.Info.Traversal.Defs

/-! # Immediate sibling boundaries in a traversed unit (DWARF 4/5 §§2.3, 7.5.3) -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Legality

/-- The first event after exactly the indicated number of open child
lists have closed. Entries inside those lists may open more lists. -/
inductive Following : Nat → List Event → Event → Prop where
  | here {x xs} : Following 0 (x :: xs) x
  | close {i j n xs x} : Following n xs x → Following (n + 1) (.close i j :: xs) x
  | leaf {d : Die} {n xs x} : d.children = false → Following (n + 1) xs x →
      Following (n + 1) (.entry d :: xs) x
  | branch {d : Die} {n xs x} : d.children = true → Following (n + 2) xs x →
      Following (n + 1) (.entry d :: xs) x

def following : Nat → List Event → Option Event
  | _, [] => none
  | 0, x :: _ => some x
  | n + 1, .close .. :: xs => following n xs
  | n + 1, .entry d :: xs => following (if d.children then n + 2 else n + 1) xs

def after (d : Die) : List Event → Option Event
  | [] => none
  | x :: xs => if x = .entry d then following (if d.children then 1 else 0) xs else after d xs

/-- Section-relative references always use ordinary Info. A unit-relative
displacement includes the header, even for a unit starting after zero. -/
def Points (id : UnitId) (r : Reference) (pos : Nat) : Prop :=
  match r with
  | .unitRelative n => id.start + n = pos
  | .sectionRelative n => id.space = .info ∧ n = pos
  | _ => False

instance (id r pos) : Decidable (Points id r pos) := by
  unfold Points
  cases r <;> infer_instance

/-- A null entry can terminate this sibling chain. It is never a
non-null target for any of the other reference checks. -/
def Neighbor (d : Die) (x : Event) : Prop :=
  d.parent.isSome ∧ ∀ other ∈ x.die?, other.parent = d.parent

instance (d x) : Decidable (Neighbor d x) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Sibling (u : DebugUnit) (d : Die) (r : Reference) (x : Event) : Prop :=
  Neighbor d x ∧ Points u.header.id r (Traversal.Record.event u.header.id x).extent.start ∧
    ∃ before rest, u.body = before ++ .entry d :: rest ∧
      Following (if d.children then 1 else 0) rest x

def sibling (u : DebugUnit) (d : Die) (r : Reference) : Except Error Event :=
  match after d u.body with
  | none => .error (.invalid "no sibling boundary")
  | some x =>
    if Neighbor d x ∧ Points u.header.id r (Traversal.Record.event u.header.id x).extent.start then
      .ok x
    else .error (.mismatch "sibling boundary")

end Silmaril.Dwarf.Info.Legality
