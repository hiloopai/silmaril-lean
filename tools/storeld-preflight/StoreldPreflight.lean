module

import Silmaril.Elf.Link.Storeld.Cli.Defs
import Silmaril.Elf.Link.Storeld.SysLoader.Sha256
import Silmaril.Elf.Link.Storeld.Preflight.ExampleDefs
import Silmaril.Elf.Link.Storeld.Admission.Codec.Defs
import Silmaril.Elf.Link.Storeld.Admission.ExampleDefs
import Std.Time

/-!
# `storeld-preflight`: verified preflight before unmodified upstream `storeld-run`

```text
storeld-preflight [--check-only] [--stats] [--root-sha256 HEX] [--loader PATH]
                  [--fs-root DIR [--unsafe-fs-root-dispatch]]
                  [--kairos-store FILE --kairos-cert FILE
                   --chronos-store FILE --chronos-cert FILE [--now UNIX_SEC]]
                  [--] ROOT [ARGS...]
storeld-preflight --dump-fixtures DIR
```

The tool reads ROOT and its transitive references into an `Fs.FileSystem`
snapshot, then evaluates `Cli.dispatch SysLoader.sha256`. That function calls
`Preflight.check` and returns `Upstream.wrapperArgs` only when the check
produces a certificate. A rejection exits with the error's code (126 or 127)
and never starts the loader. On success the tool spawns the loader with the
returned argv (`--verify -- ROOT ARGS...`), inherits stdio and exits with the
loader's status. `--stats` sets `STORELD_STATS=1` in the loader environment,
which `Upstream.parseCli` reads, so the argv is exactly `wrapperArgs`.

The snapshot reader reads each regular file once. The checker sees exactly
those bytes. It reads at most `maxImages` files in upstream discovery order,
which is enough for the checker's capacity decision. It omits missing files
(the checker then returns 127), and rejects symlinks, directories and other
non-regular files (126), unreadable files (127), paths that are not UTF-8
(126) and files over `maxFileBytes` (126).

Trust boundary: the loader reopens every path after the check. With
`--verify` it re-hashes each dependency against the reference digest, so a
substituted dependency is refused. Upstream has no digest for the root. The
root bytes are bound by this check (and `--root-sha256`, when given) only while
the path is immutable, for example in a read-only `/nix/store`.

`--fs-root DIR` reads every path P from `DIR/P`. The loader would open P
itself, so the flag is limited to `--check-only` unless
`--unsafe-fs-root-dispatch` is also given. The tests use that flag with
fake loaders.

Admission: with the four admission files the tool evaluates
`Cli.dispatchAdmitted SysLoader.sha256 … Mtc.sha256Hash` instead, which runs
`Admission.check`: the preflight, then the Kairos plane (the root image's digest
is in the proof log under a live checker epoch), then the Chronos plane (it is
in the operational log, unpruned, unrevoked, valid at `--now` under a fresh
landmark). The files use the canonical formats of `Admission.Codec`. Witnesses
are Merkle inclusion proofs into landmarks the trust stores pin: no signature
is checked, so the trust stores are the trust anchor and must reach the host
over an authenticated channel. `--now` defaults to the system wall clock.
Giving some admission flags but not all four files is a usage error (2). An
admission file that cannot be read or does not decode exits 126, as does every
Kairos or Chronos refusal. Diagnostics name the plane: `preflight:`,
`kairos:` or `chronos:`. No admission failure starts the loader.

Exit codes: 0 (check passed, or the loader's status), 2 (usage), 126/127
(preflight or snapshot rejection), 126 (admission material or refusal).
-/

open Silmaril.Elf.Link.Storeld
open Silmaril.Process.LPS
open Silmaril.X86.Link (Blob)

namespace StoreldPreflight

/-- The largest file the snapshot reader admits. The checker runs the
reference `SysLoader.sha256` on byte lists, which is quadratic in the file
size: about 0.4 s at 64 KiB and 30 s at 1 MiB. -/
def maxFileBytes : Nat := 1024 * 1024

def usage : String :=
  "usage: storeld-preflight [--check-only] [--stats] [--root-sha256 HEX] [--loader PATH]\n" ++
  "                         [--fs-root DIR [--unsafe-fs-root-dispatch]]\n" ++
  "                         [--kairos-store FILE --kairos-cert FILE\n" ++
  "                          --chronos-store FILE --chronos-cert FILE [--now UNIX_SEC]]\n" ++
  "                         [--] ROOT [ARGS...]\n" ++
  "       storeld-preflight --dump-fixtures DIR\n"

structure Options where
  checkOnly : Bool := false
  stats : Bool := false
  pin : Option Digest := none
  loader : Option String := none
  fsRoot : Option String := none
  unsafeDispatch : Bool := false
  dump : Option String := none
  root : Option String := none
  args : List String := []
  kairosStore : Option String := none
  kairosCert : Option String := none
  chronosStore : Option String := none
  chronosCert : Option String := none
  now : Option Nat := none

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexBytes : List Char → Option (List (BitVec 8))
  | [] => some []
  | hi :: lo :: rest => do
    let b := (← hexDigit hi) * 16 + (← hexDigit lo)
    return BitVec.ofNat 8 b :: (← hexBytes rest)
  | [_] => none

/-- A conventional SHA-256 hex string in STORELD1 wire order, as `SysLoader.sha256` packs it. -/
def parseDigest (s : String) : Option Digest := do
  guard (s.length = 64)
  let bytes ← hexBytes s.toList
  return BitVec.ofNat 256 (Blob.valueLE bytes)

def digestHex (d : Digest) : String :=
  String.join <| (List.range 32).map fun i =>
    let b := (d.toNat >>> (8 * i)) % 256
    let s := String.ofList (Nat.toDigits 16 b)
    if s.length < 2 then "0" ++ s else s

/-- Decimal UNIX seconds that fit `uint64`. -/
def parseSeconds (s : String) : Option Nat :=
  if !s.isEmpty && s.length ≤ 20 && s.all Char.isDigit then
    let n := s.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
    if n < 2 ^ 64 then some n else none
  else none

def parseArgs : Options → List String → Except String Options
  | o, [] => .ok o
  | o, "--" :: rest =>
    match rest with
    | [] => .error "missing ROOT after --"
    | root :: args => .ok { o with root := some root, args := args }
  | o, "--check-only" :: rest => parseArgs { o with checkOnly := true } rest
  | o, "--stats" :: rest => parseArgs { o with stats := true } rest
  | o, "--unsafe-fs-root-dispatch" :: rest => parseArgs { o with unsafeDispatch := true } rest
  | o, "--root-sha256" :: hex :: rest =>
    match parseDigest hex with
    | some d => parseArgs { o with pin := some d } rest
    | none => .error s!"--root-sha256 expects 64 hex digits, got '{hex}'"
  | o, "--loader" :: path :: rest => parseArgs { o with loader := some path } rest
  | o, "--fs-root" :: dir :: rest => parseArgs { o with fsRoot := some dir } rest
  | o, "--dump-fixtures" :: dir :: rest => parseArgs { o with dump := some dir } rest
  | o, "--kairos-store" :: file :: rest => parseArgs { o with kairosStore := some file } rest
  | o, "--kairos-cert" :: file :: rest => parseArgs { o with kairosCert := some file } rest
  | o, "--chronos-store" :: file :: rest => parseArgs { o with chronosStore := some file } rest
  | o, "--chronos-cert" :: file :: rest => parseArgs { o with chronosCert := some file } rest
  | o, "--now" :: secs :: rest =>
    match parseSeconds secs with
    | some n => parseArgs { o with now := some n } rest
    | none => .error s!"--now expects decimal UNIX seconds below 2^64, got '{secs}'"
  | o, arg :: rest =>
    if arg.startsWith "-" then .error s!"unknown or incomplete option '{arg}'"
    else .ok { o with root := some arg, args := rest }

def pathOf (s : String) : Fs.Path := s.toUTF8.toList.map UInt8.toBitVec

def pathString? (p : Fs.Path) : Option String :=
  String.fromUTF8? ⟨(p.map UInt8.ofBitVec).toArray⟩

def showPath (p : Fs.Path) : String :=
  (pathString? p).getD s!"<{p.length} non-UTF-8 bytes>"

def describe : Preflight.Error → String
  | .notFound p => s!"missing store path {showPath p}"
  | .badPath p => s!"invalid path '{showPath p}'"
  | .tooManyImages => s!"closure exceeds {maxImages} store paths"
  | .malformed p => s!"{showPath p} is outside the admitted STORELD1 format profile"
  | .hashMismatch p => s!"SHA-256 mismatch for {showPath p}"
  | .noEntry => "root image has no entry point"
  | .cycle => "reference graph has a cycle"
  | .binding => "slot, path, digest or export binding check failed"

open Admission in
def describeKairos : Kairos.Error → String
  | .unknownLandmark => "unknown landmark"
  | .invalidSubtree => "landmark is not a valid subtree"
  | .unencodable => "entry does not fit the leaf format"
  | .badProof => "inclusion proof does not reach the landmark"
  | .rootMismatch => "entry is for another root image"
  | .retiredEpoch e => s!"retired epoch {e}"
  | .claimMismatch => "claim is not the required claim"

open Admission in
def describeChronos : Chronos.Error → String
  | .unknownLandmark => "unknown landmark"
  | .invalidSubtree => "landmark is not a valid subtree"
  | .unencodable => "entry does not fit the leaf format"
  | .pruned i m => s!"pruned index {i} < {m}"
  | .revoked i => s!"revoked index {i}"
  | .futureLandmark => "future landmark"
  | .staleLandmark => "stale landmark"
  | .notYetValid => "not yet valid"
  | .expired => "expired"
  | .badProof => "inclusion proof does not reach the landmark"
  | .rootMismatch => "entry is for another root image"
  | .policyMismatch => "policy is not the required policy"

/-- The refusing plane and its reason. -/
def describeAdmission : Admission.Error → String
  | .preflight e => s!"preflight: {describe e}"
  | .kairos e => s!"kairos: {describeKairos e}"
  | .chronos e => s!"chronos: {describeChronos e}"

/-- A snapshot rejection outside the checker. -/
structure ReadError where
  code : UInt8
  message : String

def diskPath (fsRoot : Option String) (path : String) : String :=
  match fsRoot with
  | none => path
  | some dir => if path.startsWith "/" then dir ++ path else dir ++ "/" ++ path

/-- Read one file. `none` means the path does not exist. -/
def readOne (fsRoot : Option String) (path : Fs.Path) :
    ExceptT ReadError IO (Option (List Byte)) := do
  let some name := pathString? path
    | throw ⟨126, s!"path is not UTF-8: {showPath path}"⟩
  let disk := diskPath fsRoot name
  let info ← match ← (System.FilePath.symlinkMetadata disk).toBaseIO with
    | .ok info => pure info
    | .error (.noFileOrDirectory ..) => return none
    | .error e => throw ⟨127, s!"cannot inspect {disk}: {e}"⟩
  match info.type with
  | .file => pure ()
  | .symlink => throw ⟨126, s!"refusing symlink {disk}"⟩
  | .dir => throw ⟨126, s!"refusing directory {disk}"⟩
  | .other => throw ⟨126, s!"refusing non-regular file {disk}"⟩
  if info.byteSize.toNat > maxFileBytes then
    throw ⟨126, s!"{disk} exceeds the {maxFileBytes}-byte snapshot bound"⟩
  let bytes ← match ← (IO.FS.readBinFile disk).toBaseIO with
    | .ok bytes => pure bytes
    | .error e => throw ⟨127, s!"cannot read {disk}: {e}"⟩
  if bytes.size > maxFileBytes then
    throw ⟨126, s!"{disk} exceeds the {maxFileBytes}-byte snapshot bound"⟩
  return some (bytes.toList.map UInt8.toBitVec)

/-- Paths referenced by a file, when it parses. A file that does not parse is
still in the snapshot, and the checker rejects it. -/
def refsOf (bytes : List Byte) : List Fs.Path :=
  match parse (Blob.ofBytes bytes.toArray) with
  | some image => image.refs.map fun r => (r.path : Fs.Path)
  | none => []

/-- Breadth-first reading in upstream discovery order: the root, then each
read file's references in slot order. At most `maxImages` files are read.
Empty and NUL-containing paths are left to the checker (`badPath`). -/
partial def readClosure (fsRoot : Option String) (queue : List Fs.Path)
    (seen : List Fs.Path) (files : Array (Fs.Path × List Byte)) :
    ExceptT ReadError IO (Array (Fs.Path × List Byte)) := do
  match queue with
  | [] => return files
  | path :: rest =>
    if seen.contains path then readClosure fsRoot rest seen files
    else if files.size ≥ maxImages || path.isEmpty || path.contains 0 then
      readClosure fsRoot rest (path :: seen) files
    else
      match ← readOne fsRoot path with
      | none => readClosure fsRoot rest (path :: seen) files
      | some bytes =>
        readClosure fsRoot (rest ++ refsOf bytes) (path :: seen) (files.push (path, bytes))

def fail (code : UInt8) (msg : String) : IO UInt32 := do
  IO.eprintln s!"storeld-preflight: {msg}"
  return code.toUInt32

def writeFs (dir : String) (fs : Fs.FileSystem) : IO Unit := do
  for (path, bytes) in fs do
    let some name := pathString? path | throw (IO.userError "fixture path is not UTF-8")
    let file : System.FilePath := diskPath (some dir) name
    if let some parent := file.parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile file ⟨(bytes.map UInt8.ofBitVec).toArray⟩

def writeBytes (file : String) (bytes : Silmaril.Formats.Mtc.Bytes) : IO Unit :=
  IO.FS.writeBinFile file ⟨bytes.toArray⟩

open Admission Admission.Example in
/-- The trust stores and witnesses of `Admission.ExampleDefs`, encoded with
`Admission.Codec`, for the "ok" fixture's root. `manifest` lists the proved
verdict of each combination: the files, `--now`, the exit code, the theorem and
the reason printed after the plane. -/
def dumpAdmissionFixtures (dir : String) : IO Nat := do
  let files : List (String × Silmaril.Formats.Mtc.Bytes) :=
    [("kairos.store", kairosStore.encode), ("kairos.cert", kairosWitness.encode),
     ("kairos-coalesced.store", kairosStoreCoalesced.encode),
     ("kairos-coalesced.cert", (kairosWitness.coalesce 1 coalesceProof).encode),
     ("kairos-retired.store", (kairosStore.retire 3).encode),
     ("chronos.store", chronosStore.encode), ("chronos.cert", chronosWitness.encode),
     ("chronos-revoked.store", (chronosStore.revoke ⟨0, 2⟩).encode),
     ("chronos-pruned.store", (chronosStore.prune 1).encode)]
  IO.FS.createDirAll dir
  for (name, bytes) in files do
    writeBytes (dir ++ "/" ++ name) bytes
  let k := "kairos.store kairos.cert"
  let c := "chronos.store chronos.cert"
  let cases : List String :=
    [s!"accepted {k} {c} {now} 0 Cli.Example.accepted -",
     s!"coalesced kairos-coalesced.store kairos-coalesced.cert {c} {now} 0 Cli.Example.coalesced -",
     s!"retired kairos-retired.store kairos.cert {c} {now} 126 Cli.Example.retired kairos: retired epoch 3",
     s!"expired {k} {c} 2000 126 Cli.Example.expired chronos: expired",
     s!"not-yet-valid {k} {c} 999 126 Cli.Example.notYetValid chronos: not yet valid",
     s!"future-landmark {k} {c} 1050 126 Cli.Example.futureLandmark chronos: future landmark",
     s!"stale-landmark {k} {c} 1701 126 Cli.Example.staleLandmark chronos: stale landmark",
     s!"revoked {k} chronos-revoked.store chronos.cert {now} 126 Cli.Example.revoked chronos: revoked index 0",
     s!"pruned {k} chronos-pruned.store chronos.cert {now} 126 Cli.Example.pruned chronos: pruned index 0 < 1"]
  let header :=
    "# Admission.ExampleDefs, encoded with Admission.Codec, for the root of ../ok.\n" ++
    s!"now {now}\nnot-before {chronosEntry.notBefore}\nnot-after {chronosEntry.notAfter}\n" ++
    s!"issued-at {chronosLandmark.issuedAt}\nmax-landmark-age {chronosStore.maxLandmarkAge}\n" ++
    s!"kairos-epoch {kairosEntry.checkerEpoch}\n" ++
    "# case kairos-store kairos-cert chronos-store chronos-cert now exit theorem reason\n"
  IO.FS.writeFile (dir ++ "/manifest") (header ++ String.join (cases.map ("case " ++ · ++ "\n")))
  return files.length

/-- The Phase 3a fixture filesystems with their proved verdicts. The cycle
theorem uses the constant test digest `cycleDigest`. Under SHA-256 the root's
reference to the patched counter fails authentication first, also with 126. -/
def dumpFixtures (dir : String) : IO UInt32 := do
  let root := showPath (Example.rootImage.name : Fs.Path)
  let pin := digestHex Example.rootDigest
  let cases : List (String × Fs.FileSystem × Bool × Nat × String) :=
    [("ok", SysLoader.Example.filesystem, true, 0, "Preflight.Example.accepted"),
     ("missing-dep", Preflight.Example.missingFs, true, 127, "Preflight.Example.missing_rejected"),
     ("tampered-byte", Preflight.Example.tamperedFs, true, 126,
       "Preflight.Example.tamper_rejected"),
     ("cycle", Preflight.Example.cyclicFs, false, 126,
       "Preflight.Example.cycle_rejected (cycleDigest); SHA-256 rejects the counter digest"),
     ("malformed-entry", Preflight.Example.malformedFs, false, 126,
       "Preflight.Example.malformed_rejected")]
  IO.FS.createDirAll dir
  let mut manifest := s!"# case pinned expected-exit theorem\nroot {root}\nroot-sha256 {pin}\n"
  for (name, fs, pinned, code, thm) in cases do
    writeFs (dir ++ "/" ++ name) fs
    manifest := manifest ++ s!"case {name} {if pinned then "pinned" else "unpinned"} {code} {thm}\n"
  IO.FS.writeFile (dir ++ "/manifest") manifest
  let admission ← dumpAdmissionFixtures (dir ++ "/admission")
  IO.println s!"storeld-preflight: wrote {cases.length} fixtures to {dir}"
  IO.println s!"storeld-preflight: wrote {admission} admission files to {dir}/admission"
  return 0

/-- A loader name without a slash is searched on `PATH`, as `execvp` does.
Resolving first lets a missing loader exit with 127 like a shell. -/
def resolveLoader (name : String) : IO (Option String) := do
  if name.contains '/' then
    return if ← System.FilePath.pathExists name then some name else none
  let dirs := ((← IO.getEnv "PATH").getD "").splitOn ":"
  for dir in dirs do
    let candidate := (if dir.isEmpty then "." else dir) ++ "/" ++ name
    if ← System.FilePath.pathExists candidate then return some candidate
  return none

/-- The largest admission file the tool reads. -/
def maxAdmissionBytes : Nat := 1024 * 1024

/-- What an admission file's first eight bytes say it is. -/
def fileKind (bytes : Silmaril.Formats.Mtc.Bytes) : Option String :=
  let head := bytes.take 8
  if head = Admission.Codec.kairosStoreMagic then some "a Kairos trust store"
  else if head = Admission.Codec.chronosStoreMagic then some "a Chronos trust store"
  else if head = Admission.Wire.kairosTag then some "a Kairos cert"
  else if head = Admission.Wire.chronosTag then some "a Chronos cert"
  else none

def refuseAdmission {β : Type} (plane why : String) : ExceptT ReadError IO β :=
  throw ⟨126, s!"REFUSED (126): {plane}: {why}"⟩

/-- Read one admission file and decode it. Every failure is a 126 refusal of `plane`. -/
def readAdmission {α : Type} (plane what : String) (decode : Silmaril.Formats.Mtc.Bytes → Option α)
    (path : String) : ExceptT ReadError IO α := do
  let info ← match ← (System.FilePath.metadata path).toBaseIO with
    | .ok info => pure info
    | .error e => refuseAdmission plane s!"cannot read {what} {path}: {e}"
  if info.type != .file then refuseAdmission plane s!"{what} {path} is not a regular file"
  if info.byteSize.toNat > maxAdmissionBytes then
    refuseAdmission plane s!"{what} {path} exceeds {maxAdmissionBytes} bytes"
  let bytes ← match ← (IO.FS.readBinFile path).toBaseIO with
    | .ok bytes => pure bytes.toList
    | .error e => refuseAdmission plane s!"cannot read {what} {path}: {e}"
  if bytes.length > maxAdmissionBytes then
    refuseAdmission plane s!"{what} {path} exceeds {maxAdmissionBytes} bytes"
  match decode bytes with
  | some value => pure value
  | none =>
    let kind := match fileKind bytes with
      | some kind => s!" (it is {kind})"
      | none => ""
    refuseAdmission plane s!"{path} is not a canonical {plane} {what}{kind}"

/-- The system wall clock in UNIX seconds. -/
def wallClock : IO (Option Nat) := do
  let secs := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  return if secs < 0 then none else some secs.toNat

/-- The admission files, when all four are given. Some but not all is a usage
error, as is `--now` without them. -/
def admissionFiles (o : Options) : Except String (Option (String × String × String × String)) :=
  match o.kairosStore, o.kairosCert, o.chronosStore, o.chronosCert with
  | some ks, some kc, some cs, some cc => .ok (some (ks, kc, cs, cc))
  | none, none, none, none =>
    if o.now.isSome then .error "--now needs the admission files" else .ok none
  | _, _, _, _ =>
    .error ("admission needs all of --kairos-store, --kairos-cert, --chronos-store " ++
      "and --chronos-cert")

open Silmaril.Formats Admission in
def readAdmissionInput (o : Options) (files : String × String × String × String) :
    ExceptT ReadError IO Cli.AdmissionInput := do
  let (ks, kc, cs, cc) := files
  let kairosStore ← readAdmission "kairos" "trust store" Kairos.TrustStore.decode ks
  let kairosWitness ← readAdmission "kairos" "cert" Kairos.Witness.decode kc
  let chronosStore ← readAdmission "chronos" "trust store" Chronos.TrustStore.decode cs
  let chronosWitness ← readAdmission "chronos" "cert" Chronos.Witness.decode cc
  let now ← match o.now with
    | some now => pure now
    | none => match ← wallClock with
      | some now => pure now
      | none => throw ⟨126, "REFUSED (126): chronos: the system clock is before 1970"⟩
  return ⟨kairosStore, kairosWitness, chronosStore, now, chronosWitness⟩

/-- Report an accepted check, or start the loader with the accepted argv. -/
def launch (o : Options) (acc : Cli.Accepted) (note : String) : IO UInt32 := do
  let rootHash := (acc.closure.head?.map fun f => digestHex f.2).getD "?"
  let summary := s!"OK {acc.closure.length} store paths, root sha256:{rootHash}{note}"
  if o.checkOnly then
    IO.println s!"storeld-preflight: {summary}"
    if o.stats then
      for (path, hash) in acc.closure do
        IO.println s!"  {digestHex hash}  {showPath path}"
    return 0
  if o.stats then
    IO.eprintln s!"storeld-preflight: {summary}"
  let some args := (acc.argv.drop 1).mapM pathString?
    | fail 126 "loader argv is not UTF-8"
  let name := o.loader.getD ((← IO.getEnv "STORELD_RUN").getD "storeld-run")
  let some loader ← resolveLoader name
    | fail 127 s!"cannot find loader {name}"
  let env := if o.stats then #[("STORELD_STATS", some "1")] else #[]
  let child ← try
      IO.Process.spawn { cmd := loader, args := args.toArray, env := env }
    catch e => return ← fail 127 s!"cannot start loader {loader}: {e}"
  child.wait

def run (o : Options) : IO UInt32 := do
  let some root := o.root | fail 2 ("missing ROOT\n" ++ usage)
  if o.fsRoot.isSome && !o.checkOnly && !o.unsafeDispatch then
    return ← fail 2 "--fs-root is limited to --check-only (see --unsafe-fs-root-dispatch)"
  let admission ← match admissionFiles o with
    | .ok files => pure files
    | .error msg => return ← fail 2 (msg ++ "\n" ++ usage)
  let input ← match admission with
    | none => pure none
    | some files => match ← (readAdmissionInput o files).run with
      | .ok input => pure (some input)
      | .error e => return ← fail e.code e.message
  let rootPath := pathOf root
  let files ← match ← (readClosure o.fsRoot [rootPath] [] #[]).run with
    | .ok files => pure files
    | .error e =>
      let msg := if input.isSome then s!"REFUSED ({e.code}): preflight: {e.message}" else e.message
      return ← fail e.code msg
  let fs := Cli.snapshot files.toList
  match input with
  | none =>
    match Cli.dispatch SysLoader.sha256 fs rootPath o.pin (o.args.map pathOf) with
    | .error e => fail e.exitCode.toUInt8 s!"REFUSED ({e.exitCode}): {describe e}"
    | .ok acc => launch o acc ""
  | some input =>
    match Cli.dispatchAdmitted SysLoader.sha256 fs rootPath o.pin Silmaril.Formats.Mtc.sha256Hash
        input (o.args.map pathOf) with
    | .error e => fail e.exitCode.toUInt8 s!"REFUSED ({e.exitCode}): {describeAdmission e}"
    | .ok acc =>
      let note := s!", admitted: kairos epoch {input.kairosWitness.entry.checkerEpoch}, " ++
        s!"chronos [{input.chronosWitness.entry.notBefore}, {input.chronosWitness.entry.notAfter})" ++
        s!" at {input.now}"
      launch o acc note

end StoreldPreflight

open StoreldPreflight in
public def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.print usage
    return 0
  match parseArgs {} args with
  | .error msg => fail 2 (msg ++ "\n" ++ usage)
  | .ok o =>
    match o.dump with
    | some dir =>
      if o.root.isSome then fail 2 ("--dump-fixtures takes no ROOT\n" ++ usage)
      else dumpFixtures dir
    | none => run o
