module

public import Silmaril.Formats.Sqlite.Wal.Defs
public import Silmaril.Formats.Sqlite.File.Header.Defs

/-! # Bounded observations of a detached SQLite WAL

Keep the original bytes, including invalid and torn tails. Frame numbers are
one-based. Geometry in the raw view is just the stored word. Only `Valid`
certifies the geometry and the extent of the checksum chain.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Wal.Wire

structure Raw where
  source : ByteArray

def Raw.header? (r : Raw) : Option Header :=
  if headerSize ≤ r.source.size then some (Header.read r.source) else none

structure Frame where
  pageNumber : Nat
  commitSize : Nat
  salt1 : UInt32
  salt2 : UInt32
  stored : Checksum
  page : File.View

/-- Even a frame after the first failed checksum is physically observable. -/
def Raw.frame? (r : Raw) (k : Nat) : Option Frame := do
  let h ← r.header?
  guard (k != 0)
  let b := r.source
  let offset := frameOffset h k
  let page ← (File.View.ofByteArray b).sub? (offset + frameHeaderSize) h.pageSize
  return ⟨pageNumber b h k, commitSize b h k, be32 b (offset + 8),
    be32 b (offset + 12), storedSum b h k, page⟩

/-- An incomplete header or the residue after all physically complete frames. -/
def Raw.residue (r : Raw) : ByteArray :=
  match r.header? with
  | none => r.source
  | some h => r.source.extract (frameEnd h (frameCount r.source h)) r.source.size

/-- Canonical summary of the maximal valid prefix, including an empty prefix.
There is no requirement on bytes past the first bad or missing frame. -/
def Valid (b : ByteArray) (l : Log) : Prop :=
  headerSize ≤ b.size ∧ l.header = Header.read b ∧ headerOk b l.header = true ∧
    l.header.version = formatVersion ∧ MaxValidPrefix b l.header l.validFrames ∧
    LastCommit b l.header l.lastCommit ∧
    l.dbSize = (if l.lastCommit = 0 then 0 else commitSize b l.header l.lastCommit)

/-- Check the entire input byte budget before recovery. A header-only wire
image can be valid even though recovery classifies it as absent. -/
def recognize? (maxBytes : Nat) (b : ByteArray) : Option Log :=
  if b.size > maxBytes then none else
  if b.size = headerSize then
    let h := Header.read b
    if headerOk b h && h.version == formatVersion then some ⟨h, 0, 0, 0⟩ else none
  else
    match recover b with
    | .log l => some l
    | _ => none

/-- A stricter wire profile. Valid but uncommitted frames are permitted. -/
def Whole (b : ByteArray) (l : Log) : Prop :=
  Valid b l ∧ frameEnd l.header l.validFrames = b.size

def recognizeWhole? (maxBytes : Nat) (b : ByteArray) : Option Log :=
  (recognize? maxBytes b).filter fun l => frameEnd l.header l.validFrames == b.size

structure Checked extends Raw where
  log : Log
  valid : Valid source log

def Checked.snapshot (c : Checked) (base : ByteArray) : Snapshot :=
  c.log.snapshot c.source base

/-- Consecutive commit points delimit the transaction's frames `(before, mark]`.
Zero is the boundary before the first transaction. -/
def Transaction (b : ByteArray) (h : Header) (before mark : Nat) : Prop :=
  before < mark ∧ CommitPoint b h before ∧ CommitPoint b h mark ∧
    ∀ k, before < k → k < mark → ¬ IsCommit b h k

/-- Look back through a prefix for its most recent nonzero size field. -/
def preceding (b : ByteArray) (h : Header) : Nat → Nat
  | 0 => 0
  | k + 1 => if commitSize b h (k + 1) = 0 then preceding b h k else k + 1

/-- Query a transaction by its final frame. Use a recognized log for the bound. -/
def transaction? (b : ByteArray) (l : Log) (mark : Nat) : Option Nat :=
  if 0 < mark ∧ mark ≤ l.validFrames ∧ commitSize b l.header mark ≠ 0 then
    some (preceding b l.header (mark - 1))
  else none

end Silmaril.Formats.Sqlite.Wal.Wire
