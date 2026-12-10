module

public import Silmaril.Machine.X86.Paging.Linear.Defs

/-! Structural single-stage maps. No entry words or physical table reads
occur in this layer. -/

@[expose] public section

namespace Silmaril.Machine.X86.Paging

inductive Branch (p : Profile) : Nat → Type where
  | absent {n} : Branch p n
  | page {n} (leaf : Page p n) : Branch p n
  | link {n} (flags : Flags) (children : Index → Branch p n) : Branch p (n + 1)

abbrev Tree (p : Profile) (n : Nat) := Index → Branch p n

abbrev Root (p : Profile) (m : Mode) := Tree p m.top

/-- Preserve the leaf attributes and separately record the root-to-leaf
link flags. Only U/S, R/W and execute permission are intersected. -/
structure Translation (p : Profile) where
  size : Size
  frame : Frame p size
  physical : Physical p
  links : List Flags
  flags : Flags
  attributes : Attributes
  deriving DecidableEq, Repr

variable {p : Profile} {n : Nat}

def Page.resolve (page : Page p n) (w : BitVec 64) : Translation p :=
  ⟨page.size, page.frame, page.frame.translate w, [], page.flags, page.attributes⟩

def Translation.prepend (f : Flags) (t : Translation p) : Translation p :=
  { t with links := f :: t.links }

def Translation.rights (t : Translation p) : Rights :=
  t.links.foldr (fun f r => f.rights.meet r) t.flags.rights

/-- PAT selector for the final page, before memory-type resolution. -/
def Translation.patIndex (t : Translation p) : Nat :=
  4 * t.attributes.pat.toNat + 2 * t.flags.pcd.toNat + t.flags.pwt.toNat

/-- Graph of the induced partial map. There is no rule for an absent slot. -/
inductive Maps (w : BitVec 64) : {n : Nat} → Tree p n → Translation p → Prop where
  | page {n : Nat} {tree : Tree p n} {leaf : Page p n}
      (selected : tree (digit w n) = .page leaf) : Maps w tree (leaf.resolve w)
  | link {n : Nat} {tree : Tree p (n + 1)} {f : Flags} {child : Tree p n} {t : Translation p}
      (selected : tree (digit w (n + 1)) = .link f child)
      (below : Maps w child t) : Maps w tree (t.prepend f)

def lookup (w : BitVec 64) {n : Nat} (tree : Tree p n) : Option (Translation p) :=
  match n, tree (digit w n) with
  | _, .absent => none
  | _, .page leaf => some (leaf.resolve w)
  | _ + 1, .link flags child => (lookup w child).map (Translation.prepend flags)
termination_by structural n

/-- Mode-indexed partial function on canonical addresses. -/
def addressMap (m : Mode) (tree : Root p m) (v : m.Input) : Option (Translation p) :=
  lookup v.raw.toBitVec tree

end Silmaril.Machine.X86.Paging
