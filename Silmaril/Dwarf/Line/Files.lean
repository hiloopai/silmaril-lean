module

public import Silmaril.Dwarf.Line.Machine
public import Silmaril.Dwarf.Line.Digest

/-! # POSIX path spelling and file metadata (DWARF 5 issue 210628.1) -/

@[expose] public section
namespace Silmaril.Dwarf.Line

/-- Byte-level POSIX anchoring. Preserve embedded dots, parent components
and repeated separators. Collapsing them could change symlink traversal. -/
def anchor (base part : Path) : Path :=
  if part.head? = some 47 then part
  else if part = [] ∨ part = [46] then base
  else if base.getLast? = some 47 then base ++ part
  else base ++ [47] ++ part

/-- Three possible spellings, without consulting the host filesystem. -/
inductive Anchored (base part : Path) : Path → Prop where
  | absolute : part.head? = some 47 → Anchored base part part
  | current : part = [] ∨ part = [46] → Anchored base part base
  | relative {sep} : part.head? ≠ some 47 → part ≠ [] → part ≠ [46] →
      ((base.getLast? = some 47 ∧ sep = []) ∨ (base.getLast? ≠ some 47 ∧ sep = [47])) →
      Anchored base part (base ++ sep ++ part)

/-- Require an absolute image directory and a real file name. Empty
subdirectory means directory zero. A missing compilation directory is
not silently supplied by the process running the checker. -/
def FileKey.usable (key : FileKey) (imageDir : Path) : Prop :=
  imageDir.head? = some 47 ∧ key.compilationDir ≠ [] ∧ key.name ≠ [] ∧
  key.name ≠ [46] ∧ 0 ∉ imageDir ∧ 0 ∉ key.compilationDir ∧ 0 ∉ key.directory ∧ 0 ∉ key.name

instance (k : FileKey) (p : Path) : Decidable (k.usable p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def FileKey.Names (key : FileKey) (imageDir full : Path) : Prop :=
  key.usable imageDir ∧ ∃ compilation directory,
    Anchored imageDir key.compilationDir compilation ∧
    Anchored compilation key.directory directory ∧ Anchored directory key.name full

/-- Resolve relative compilation directories against the linked image's
parent. Absolute components override preceding components. -/
def FileKey.resolvePosix (key : FileKey) (imageDir : Path) : Option Path :=
  if key.usable imageDir then
    some (anchor (anchor (anchor imageDir key.compilationDir) key.directory) key.name)
  else none

/-- A compiler input snapshot. The digest and size are computed from bytes.
Modification time is optional and uses the producer's timestamp convention. -/
structure Input where
  path : Path
  bytes : List UInt8
  modified : Option (Nat ⊕ List UInt8) := none
  deriving DecidableEq, Repr

/-- Size and numeric time zero mean unavailable. Every provided digest
and opaque timestamp block is significant, including all-zero values. -/
def File.Describes (f : File) (input : Input) : Prop :=
  (f.size = none ∨ f.size = some 0 ∨ f.size = some input.bytes.length) ∧
  (f.timestamp = none ∨ f.timestamp = some (.inl 0) ∨ f.timestamp = input.modified) ∧
  (f.md5 = none ∨ f.md5 = some (Digest.md5 input.bytes))

instance (f : File) (input : Input) : Decidable (f.Describes input) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Silmaril.Dwarf.Line
