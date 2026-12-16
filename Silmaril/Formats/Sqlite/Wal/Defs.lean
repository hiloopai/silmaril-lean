module

/-! # SQLite write-ahead log: persistent format, recovery and reader snapshots

The bytes of a `-wal` file as SQLite 3.54.1 reads them during WAL-index
recovery (`walIndexRecover`, `walDecodeFrame` and `walChecksumBytes` in the
vendored amalgamation; see this topic's `README.md` for line references).

* **Format.** A 32-byte header of eight big-endian words, then frames of a
  24-byte frame header and one page each. The magic number's low bit chooses
  the byte order of the *checksum words* (1: big-endian, 0: little-endian);
  stored fields are always big-endian.
* **Chain.** The header checksum seeds a rolling checksum over every frame's
  first 8 header bytes and its page. Frame `k` is valid when it is complete,
  carries the header's salts, names a nonzero page, and stores the running
  checksum through itself. Frames are read in order and reading stops at the
  first invalid one.
* **Commit.** A frame with a nonzero database-size field commits; the last
  valid commit frame is what recovery publishes. Valid frames after it, the
  first invalid frame, everything after that, and a partial final frame are
  the ignored tail.
* **Snapshot.** A reader whose end mark is a commit point `m` sees, for each
  page, its latest copy among frames `1..m`, otherwise the page of a
  separately supplied *checkpoint base image*, and the database size stored in
  frame `m`.

Out of scope here and stated as such: how the base image came to be (the
checkpointer's backfill), the WAL-index (`-shm`) and its read marks, locks and
concurrency, and the reader optimisation that skips already backfilled frames.
`Snapshot` takes the end mark and the base image as inputs and makes no claim
about which ones a running SQLite would choose.

Fields are read through `byte`, which is total (0 past the end of the
`ByteArray`, via `getD`). Recovery guards its reads with explicit bounds
(`32 < size` before the header, `frameCount` before each frame), so there the
default never decides a verdict. `Snapshot` does not guard its WAL reads: it
accepts any header and end mark, and with a mark past the complete frames, or
a header whose page size does not fit the file, the 0 default does enter page
numbers, the commit size and frame page images. (Base reads are guarded by
`basePage`, which answers `none` for a page the base lacks.)
`Snapshot.Coherent` is a sufficient condition for in-bounds WAL reads
(`Snapshot.Coherent.frameEnd_le` in `Thms`); its `BaseCovers` field rules out
`none` pages. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Wal

/-! ## Bytes and words -/

/-- Byte `i` of `b`, or 0 past its end. The default is a value, not a
verdict: callers that must not depend on it bound `i` themselves. -/
def byte (b : ByteArray) (i : Nat) : UInt8 := b[i]?.getD 0

/-- The big-endian 32-bit word at `off` (`sqlite3Get4byte`). -/
def be32 (b : ByteArray) (off : Nat) : UInt32 :=
  (byte b off).toUInt32 <<< 24 ||| (byte b (off+1)).toUInt32 <<< 16 |||
    (byte b (off+2)).toUInt32 <<< 8 ||| (byte b (off+3)).toUInt32

/-- The little-endian 32-bit word at `off`. -/
def le32 (b : ByteArray) (off : Nat) : UInt32 :=
  (byte b (off+3)).toUInt32 <<< 24 ||| (byte b (off+2)).toUInt32 <<< 16 |||
    (byte b (off+1)).toUInt32 <<< 8 ||| (byte b off).toUInt32

/-- A checksum word in the byte order chosen by the header magic. -/
def word (bigEndian : Bool) (b : ByteArray) (off : Nat) : UInt32 :=
  if bigEndian then be32 b off else le32 b off

/-! ## The rolling checksum -/

/-- The pair `(s0, s1)` of 32-bit checksum accumulators. -/
abbrev Checksum := UInt32 × UInt32

/-- One step of the documented algorithm, modulo 2^32:
`s0 += x[i] + s1; s1 += x[i+1] + s0`. -/
def step (s : Checksum) (x0 x1 : UInt32) : Checksum :=
  let s0 := s.1 + x0 + s.2
  (s0, s.2 + x1 + s0)

/-- The documented algorithm over a list of words, taken in pairs. An odd final
word is not part of any input SQLite checksums. -/
def checksumWords : List UInt32 → Checksum → Checksum
  | x0 :: x1 :: rest, s => checksumWords rest (step s x0 x1)
  | _, s => s

/-- The words of `2 * pairs` consecutive 4-byte groups starting at `off`. -/
def words (bigEndian : Bool) (b : ByteArray) (off : Nat) : Nat → List UInt32
  | 0 => []
  | n + 1 => word bigEndian b off :: word bigEndian b (off + 4) :: words bigEndian b (off + 8) n

/-- `walChecksumBytes`: the checksum of `pairs` 8-byte groups at `off`,
continuing from `s`. Executable form of `checksumWords (words …)`
(`checksum_eq_checksumWords` in `Thms`). -/
def checksum (bigEndian : Bool) (b : ByteArray) (off : Nat) : Nat → Checksum → Checksum
  | 0, s => s
  | n + 1, s => checksum bigEndian b (off + 8) n (step s (word bigEndian b off) (word bigEndian b (off + 4)))

/-! ## Header -/

@[instance_reducible] def headerSize : Nat := 32
@[instance_reducible] def frameHeaderSize : Nat := 24
/-- `WAL_MAGIC`; the stored magic is this value or this value with bit 0 set. -/
def walMagic : UInt32 := 0x377f0682
/-- `WAL_MAX_VERSION`, the only format version 3.54.1 opens. -/
def formatVersion : UInt32 := 3007000

/-- The eight header words, decoded without judgement. -/
structure Header where
  magic : UInt32
  version : UInt32
  pageSize : Nat
  checkpointSeq : UInt32
  salt1 : UInt32
  salt2 : UInt32
  stored : Checksum
  deriving DecidableEq, Repr

def Header.read (b : ByteArray) : Header where
  magic := be32 b 0
  version := be32 b 4
  pageSize := (be32 b 8).toNat
  checkpointSeq := be32 b 12
  salt1 := be32 b 16
  salt2 := be32 b 20
  stored := (be32 b 24, be32 b 28)

/-- Checksum words are big-endian exactly when the magic's low bit is set. -/
def Header.bigEndian (h : Header) : Bool := h.magic &&& 1 == 1
def Header.magicOk (h : Header) : Bool := h.magic &&& 0xFFFFFFFE == walMagic

/-- A power of two from 512 to `SQLITE_MAX_PAGE_SIZE` = 65536. Unlike the
database header, the WAL header stores 65536 as itself. -/
def validPageSize (n : Nat) : Bool :=
  [512, 1024, 2048, 4096, 8192, 16384, 32768, 65536].contains n

/-- The checksum of the first 24 header bytes, from zero. -/
def headerSum (b : ByteArray) (h : Header) : Checksum := checksum h.bigEndian b 0 3 (0, 0)

/-- The header checks `walIndexRecover` makes before the version check; failing
any of them makes recovery ignore the whole file. -/
def headerOk (b : ByteArray) (h : Header) : Bool :=
  h.magicOk && validPageSize h.pageSize && headerSum b h == h.stored

/-! ## Frames

Frames are numbered from 1, as in SQLite; frame number 0 stands for "no
frame". -/

def frameSize (h : Header) : Nat := h.pageSize + frameHeaderSize
/-- `walFrameOffset`: where frame `k`'s header starts. Frame `0` is not a
frame; by truncated subtraction its offset is frame 1's. -/
def frameOffset (h : Header) (k : Nat) : Nat := headerSize + (k - 1) * frameSize h
/-- Where the frames `1..m` end: the WAL truncated to its first `m` frames. -/
def frameEnd (h : Header) (m : Nat) : Nat := headerSize + m * frameSize h
/-- The number of complete frames in the file (`iLastFrame`). -/
def frameCount (b : ByteArray) (h : Header) : Nat := (b.size - headerSize) / frameSize h
/-- Bytes after the last complete frame: a torn final frame, always ignored. -/
def partialBytes (b : ByteArray) (h : Header) : Nat := (b.size - headerSize) % frameSize h

def pageNumber (b : ByteArray) (h : Header) (k : Nat) : Nat := (be32 b (frameOffset h k)).toNat
/-- The database size in pages after a commit frame; 0 for other frames. -/
def commitSize (b : ByteArray) (h : Header) (k : Nat) : Nat := (be32 b (frameOffset h k + 4)).toNat
def saltsMatch (b : ByteArray) (h : Header) (k : Nat) : Bool :=
  be32 b (frameOffset h k + 8) == h.salt1 && be32 b (frameOffset h k + 12) == h.salt2
def storedSum (b : ByteArray) (h : Header) (k : Nat) : Checksum :=
  (be32 b (frameOffset h k + 16), be32 b (frameOffset h k + 20))

/-- Frame `k`'s contribution to the rolling checksum: its first 8 header bytes,
then its page. -/
def frameSum (b : ByteArray) (h : Header) (k : Nat) (s : Checksum) : Checksum :=
  checksum h.bigEndian b (frameOffset h k + frameHeaderSize) (h.pageSize / 8)
    (checksum h.bigEndian b (frameOffset h k) 1 s)

/-- The running checksum after frames `1..k`, seeded by the header checksum.
Meaningful as a validity reference only along a valid prefix. -/
def sumAfter (b : ByteArray) (h : Header) : Nat → Checksum
  | 0 => headerSum b h
  | k + 1 => frameSum b h (k + 1) (sumAfter b h k)

/-! ## Declarative chain predicates -/

/-- `walDecodeFrame` accepts frame `k`: it is complete, carries the header's
salts, names a nonzero page and stores the running checksum through itself. -/
def FrameValid (b : ByteArray) (h : Header) (k : Nat) : Prop :=
  1 ≤ k ∧ k ≤ frameCount b h ∧ saltsMatch b h k = true ∧ pageNumber b h k ≠ 0 ∧
    storedSum b h k = sumAfter b h k

/-- Frames `1..n` are all valid. -/
def ValidPrefix (b : ByteArray) (h : Header) (n : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → FrameValid b h k

/-- The valid prefix recovery reads: frames `1..n` are valid and frame `n+1`
is not (it may be missing). -/
def MaxValidPrefix (b : ByteArray) (h : Header) (n : Nat) : Prop :=
  ValidPrefix b h n ∧ ¬ FrameValid b h (n + 1)

def IsCommit (b : ByteArray) (h : Header) (k : Nat) : Prop := commitSize b h k ≠ 0

/-- A persistent commit point: the empty log, or a commit frame ending a valid
prefix. These are the end marks a reader's snapshot can be taken at. -/
def CommitPoint (b : ByteArray) (h : Header) (m : Nat) : Prop :=
  m = 0 ∨ (ValidPrefix b h m ∧ IsCommit b h m)

/-- The greatest commit point (`mxFrame` after recovery). -/
def LastCommit (b : ByteArray) (h : Header) (m : Nat) : Prop :=
  CommitPoint b h m ∧ ∀ m', CommitPoint b h m' → m' ≤ m

/-! ## Recovery (executable) -/

def frameOk (b : ByteArray) (h : Header) (k : Nat) (s : Checksum) : Bool :=
  saltsMatch b h k && pageNumber b h k != 0 && storedSum b h k == s

/-- The frame loop of `walIndexRecover`: from `k` frames read with running
checksum `s` and last commit `last`, read at most `fuel` more frames. Returns
the valid-prefix length and the last commit frame. -/
def scan (b : ByteArray) (h : Header) : (fuel k : Nat) → (s : Checksum) → (last : Nat) → Nat × Nat
  | 0, k, _, last => (k, last)
  | fuel + 1, k, s, last =>
    let s' := frameSum b h (k + 1) s
    if frameOk b h (k + 1) s' then
      scan b h fuel (k + 1) s' (if commitSize b h (k + 1) != 0 then k + 1 else last)
    else (k, last)

/-- A recovered log. `lastCommit = 0` means no transaction is visible. -/
structure Log where
  header : Header
  validFrames : Nat
  lastCommit : Nat
  dbSize : Nat
  deriving DecidableEq, Repr

/-- What recovery makes of a WAL file. -/
inductive Recovery where
  /-- At most 32 bytes: no frames are read. -/
  | absent
  /-- Bad magic, page size or header checksum: the whole file is ignored. -/
  | ignored
  /-- A valid header with a version other than 3007000: `SQLITE_CANTOPEN`. -/
  | cantOpen
  | log (l : Log)
  deriving DecidableEq, Repr

def recover (b : ByteArray) : Recovery :=
  if b.size ≤ headerSize then .absent else
  let h := Header.read b
  if !headerOk b h then .ignored else
  if h.version != formatVersion then .cantOpen else
  let r := scan b h (frameCount b h) 0 (headerSum b h) 0
  .log { header := h, validFrames := r.1, lastCommit := r.2,
         dbSize := if r.2 = 0 then 0 else commitSize b h r.2 }

/-! ## Ignored tail (executable diagnostics) -/

/-- Why frame reading stopped after the valid prefix. -/
inductive Stop where
  | endOfFile | saltMismatch | zeroPage | checksumMismatch
  deriving DecidableEq, Repr

/-- Everything recovery reads past the last commit and ignores. -/
structure Tail where
  /-- Valid frames after the last commit (an unfinished or rolled-back
  transaction that spilled to the log). -/
  uncommitted : Nat
  /-- Why reading stopped at frame `validFrames + 1`. -/
  stop : Stop
  /-- Complete frames after the stopping frame, never examined. -/
  unread : Nat
  /-- Bytes of a torn final frame. -/
  partialBytes : Nat
  deriving DecidableEq, Repr

def Log.tail (b : ByteArray) (l : Log) : Tail :=
  let h := l.header
  let k := l.validFrames + 1
  let n := frameCount b h
  { uncommitted := l.validFrames - l.lastCommit
    stop :=
      if n < k then .endOfFile
      else if !saltsMatch b h k then .saltMismatch
      else if pageNumber b h k == 0 then .zeroPage
      else .checksumMismatch
    unread := n - k
    partialBytes := partialBytes b h }

/-! ## Reader snapshots over a checkpoint base image -/

/-- Two files hold the same bytes below offset `n`. -/
def AgreeBelow (b b' : ByteArray) (n : Nat) : Prop := ∀ i, i < n → byte b i = byte b' i

/-- The latest frame among `1..m` holding page `p`. -/
def latest (b : ByteArray) (h : Header) : (m p : Nat) → Option Nat
  | 0, _ => none
  | m + 1, p => if pageNumber b h (m + 1) = p then some (m + 1) else latest b h m p

/-- The page image stored in frame `k`. -/
def framePage (b : ByteArray) (h : Header) (k : Nat) : ByteArray :=
  ⟨Array.ofFn fun (i : Fin h.pageSize) => byte b (frameOffset h k + frameHeaderSize + i)⟩

/-- Page `p` of a database file read with page size `size`, if the file holds it. -/
def basePage (base : ByteArray) (size p : Nat) : Option ByteArray :=
  if 1 ≤ p ∧ p * size ≤ base.size then
    some ⟨Array.ofFn fun (i : Fin size) => byte base ((p - 1) * size + i)⟩
  else none

/-- A reader's view: a WAL file with its header, an end mark, and a checkpoint
base image (the database file). The end mark and the base image are inputs;
choosing them is WAL-index, locking and checkpointer business. -/
structure Snapshot where
  wal : ByteArray
  header : Header
  mark : Nat
  base : ByteArray

/-- The database size in pages: the commit frame's (`sqlite3WalDbsize`), or with
an empty mark the base image's size in pages, rounded up (`pagerPagecount`).
For an empty mark this reads the base with the WAL header's page size; SQLite
uses the pager's, which this model assumes equal. -/
def Snapshot.size (s : Snapshot) : Nat :=
  if s.mark = 0 then (s.base.size + s.header.pageSize - 1) / s.header.pageSize
  else commitSize s.wal s.header s.mark

/-- Page `p` as the reader sees it. `none` outside `1..size`, and when neither
the log nor the base image holds the whole page (SQLite zero-fills a short
read there; this model makes no claim). -/
def Snapshot.page? (s : Snapshot) (p : Nat) : Option ByteArray :=
  if p = 0 ∨ s.size < p then none else
  match latest s.wal s.header s.mark p with
  | some k => some (framePage s.wal s.header k)
  | none => basePage s.base s.header.pageSize p

/-- The whole database image the reader sees, page by page. -/
def Snapshot.image? (s : Snapshot) : Option ByteArray :=
  (List.range s.size).foldlM (fun acc i => (acc ++ ·) <$> s.page? (i + 1)) ByteArray.empty

/-- The snapshot of a recovered log at its last commit. -/
def Log.snapshot (b : ByteArray) (l : Log) (base : ByteArray) : Snapshot :=
  ⟨b, l.header, l.lastCommit, base⟩

/-! ## Coherent reader parameters

`Snapshot` takes its header, end mark and base image as free inputs.
`Snapshot.Coherent` ties them to the bytes: the header is the one stored in
the WAL and passes recovery's checks, the mark is a persistent commit point of
those bytes (the empty mark `0` included), and the base image holds, in full,
every page in the database size that no frame up to the mark supplies.

It says nothing about *which* base image: that the base is what a correct
checkpointer left behind for this WAL generation (provenance) is not part of
it. Nor does it say which commit point a running SQLite would choose. -/

/-- Some frame among `1..m` names page `p`. Stated directly over frame
numbers, independently of the `latest` search. -/
def InLog (b : ByteArray) (h : Header) (m p : Nat) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ m ∧ pageNumber b h k = p

/-- The base image holds, in full, every page `1..n` that frames `1..m` do not
supply, read with the header's page size. Availability and size only: the
page contents are unconstrained. -/
def BaseCovers (b : ByteArray) (h : Header) (m n : Nat) (base : ByteArray) : Prop :=
  ∀ p, 1 ≤ p → p ≤ n → ¬ InLog b h m p → p * h.pageSize ≤ base.size

/-- Reader parameters that are consistent with the bytes they read. -/
structure Snapshot.Coherent (s : Snapshot) : Prop where
  /-- The WAL holds a whole header, -/
  headerBytes : headerSize ≤ s.wal.size
  /-- and the snapshot's header is the one it stores, -/
  headerRead : s.header = Header.read s.wal
  /-- which passes the magic, page-size and checksum checks -/
  headerOk : headerOk s.wal s.header = true
  /-- and has the only version SQLite opens. -/
  version : s.header.version = formatVersion
  /-- The end mark is a commit point of these bytes: `0`, or a commit frame
  ending a valid prefix. -/
  commit : CommitPoint s.wal s.header s.mark
  /-- The base image supplies every page the log does not. -/
  base : BaseCovers s.wal s.header s.mark s.size s.base

/-- The snapshot over the WAL cut right after its end mark: no frames past the
mark, no torn bytes. -/
def Snapshot.trimmed (s : Snapshot) : Snapshot :=
  { s with wal := s.wal.extract 0 (frameEnd s.header s.mark) }

end Silmaril.Formats.Sqlite.Wal
