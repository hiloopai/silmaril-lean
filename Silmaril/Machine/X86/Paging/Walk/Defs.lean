module

public import Silmaril.Machine.X86.Paging.Tree.Defs
public import Silmaril.Machine.X86.Paging.Codec.Defs

/-! Pure walk through a single snapshot of physical table words. -/

@[expose] public section

namespace Silmaril.Machine.X86.Paging

/-- Byte address of the entry, returning an assembled little-endian word.
An unavailable read is distinct from an observed P=0. -/
abbrev Read (p : Profile) := Physical p → Option (BitVec 64)

inductive Failure where
  | unavailable | notPresent | reserved (reason : Codec.Reserved)
  deriving DecidableEq, Repr

structure Fault (p : Profile) where
  level : Nat
  address : Physical p
  cause : Failure
  deriving DecidableEq, Repr

variable {p : Profile}

def fetch (read : Read p) (n : Nat) (a : Physical p) : Except Failure (Entry p n) :=
  match read a with
  | none => .error .unavailable
  | some word => (Codec.decode p n word).mapError Failure.reserved

/-- Read precisely the selected slot. A leaf finishes immediately. -/
def walkFrom (read : Read p) (w : BitVec 64) (n : Nat) (root : Table p) :
    Except (Fault p) (Translation p) :=
  let a := slot root (digit w n)
  match n, fetch read n a with
  | _, .error e => .error ⟨n, a, e⟩
  | _, .ok .absent => .error ⟨n, a, .notPresent⟩
  | _, .ok (.page leaf) => .ok (leaf.resolve w)
  | k + 1, .ok (.table flags next) =>
    (walkFrom read w k next).map (Translation.prepend flags)
termination_by structural n

/-- The partial map forgets *why* a slot failed. The walk retains that
diagnostic. Children are functions, so constructing the tree is lazy. -/
def unfoldTable (read : Read p) : (n : Nat) → Table p → Tree p n
  | 0, root => fun i =>
    match fetch read 0 (slot root i) with
    | .ok (.page leaf) => .page leaf
    | _ => .absent
  | k + 1, root => fun i =>
    match fetch read (k + 1) (slot root i) with
    | .ok (.page leaf) => .page leaf
    | .ok (.table flags next) => .link flags (unfoldTable read k next)
    | _ => .absent

/-- A word-level invariant independent of the walk and of tree unfolding. -/
def Holds (read : Read p) (a : Physical p) {n : Nat} (e : Entry p n) : Prop :=
  ∃ w, read a = some w ∧ Codec.Encodes p n w e

inductive Stored (read : Read p) : {n : Nat} → Physical p → Branch p n → Prop where
  | absent {n a} (h : Holds read a (.absent (n := n))) :
      Stored read a (.absent (n := n))
  | page {n a} {leaf : Page p n} (h : Holds read a (.page leaf)) :
      Stored read a (.page leaf)
  | link {n a f next} {child : Tree p n}
      (h : Holds read a (.table (n := n) f next))
      (below : ∀ i, Stored read (slot next i) (child i)) :
      Stored read a (.link f child)

/-- All slots of every reachable table are readable and valid. No
disjointness is required between tables or between tables and pages. -/
def Represents (read : Read p) (root : Table p) {n : Nat} (tree : Tree p n) : Prop :=
  ∀ i, Stored read (slot root i) (tree i)

def WellFormed (read : Read p) (m : Mode) (root : Table p) : Prop :=
  ∃ tree : Root p m, Represents read root tree

def walk (m : Mode) (read : Read p) (root : Table p) (v : m.Input) :
    Except (Fault p) (Translation p) :=
  walkFrom read v.raw.toBitVec m.top root

abbrev walk4 (read : Read p) (root : Table p) (v : VirtualAddress.Virt48) :=
  walk .four read root v

abbrev walk5 (read : Read p) (root : Table p) (v : VirtualAddress.Virt57) :=
  walk .five read root v

end Silmaril.Machine.X86.Paging
