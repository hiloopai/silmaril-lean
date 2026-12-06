module

import Silmaril.Elf.Link.Storeld.Cli.Defs
import Silmaril.Elf.Link.Storeld.SysLoader.Sha256
import Silmaril.Elf.Link.Storeld.Preflight.ExampleDefs

/-!
# `storeld-preflight`: verified preflight before unmodified upstream `storeld-run`

```text
storeld-preflight [--check-only] [--stats] [--root-sha256 HEX] [--loader PATH]
                  [--fs-root DIR [--unsafe-fs-root-dispatch]] [--] ROOT [ARGS...]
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

Exit codes: 0 (check passed, or the loader's status), 2 (usage), 126/127
(preflight or snapshot rejection).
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
  "                         [--fs-root DIR [--unsafe-fs-root-dispatch]] [--] ROOT [ARGS...]\n" ++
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
  IO.println s!"storeld-preflight: wrote {cases.length} fixtures to {dir}"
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

def run (o : Options) : IO UInt32 := do
  let some root := o.root | fail 2 ("missing ROOT\n" ++ usage)
  if o.fsRoot.isSome && !o.checkOnly && !o.unsafeDispatch then
    return ← fail 2 "--fs-root is limited to --check-only (see --unsafe-fs-root-dispatch)"
  let rootPath := pathOf root
  let files ← match ← (readClosure o.fsRoot [rootPath] [] #[]).run with
    | .ok files => pure files
    | .error e => return ← fail e.code e.message
  let fs := Cli.snapshot files.toList
  match Cli.dispatch SysLoader.sha256 fs rootPath o.pin (o.args.map pathOf) with
  | .error e => fail e.exitCode.toUInt8 s!"REFUSED ({e.exitCode}): {describe e}"
  | .ok acc =>
    let rootHash := (acc.closure.head?.map fun f => digestHex f.2).getD "?"
    let summary := s!"OK {acc.closure.length} store paths, root sha256:{rootHash}"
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
