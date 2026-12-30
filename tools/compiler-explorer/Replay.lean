-- Compatibility exception: this executable-only leaf imports the pinned legacy
-- LeanChecker, which cannot be imported from a `module` file. No library imports
-- this driver. See docs/projects/compiler-explorer.md, "Kernel replay driver".
import LeanChecker

/-!
An execution driver for the pinned toolchain's kernel replay, not a new checker.
`LeanChecker.lean` at 67dafde474fbaf278d6d7f822068549bf6e532fa uses the public
`replayFromImports` below: it re-adds the target's declarations through the kernel
on top of its imports. As in the stock CLI, imported declarations are not replayed.

Discover the stock CLI's exact target/descendant set once, rather than scanning
all installed oleans once per target. Replay each selected module in a separate
process (replay.sh); the pinned multi-target CLI crashed in CI.
-/

open Lean

namespace Silmaril.Tools.CompilerExplorer

-- With canonical roots and no interior symlinks, a match for A.B must end
-- in /A/B.olean or be under /A/B/. This is only a superset: Lean still
-- chooses the first containing root and checks the actual Name prefix.
private def candidatePaths (sp : SearchPath) (targets : List String) : IO (Array System.FilePath) := do
  let fallback := SearchPath.findAllWithExt sp "olean"
  if !System.Platform.isLinux then return ← fallback
  let mut alternatives := #[]
  for target in targets do
    let parts := target.splitOn "."
    -- Only literal components, never regex syntax or escaped names.
    unless parts.all (fun s => !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_')) do
      return ← fallback
    alternatives := alternatives.push ("/".intercalate parts)
  -- Match the same literal suffixes and subtrees in one pass per olean,
  -- rather than testing two path globs per target. Use byte matching so
  -- unrelated directory names need not be valid in the caller's locale.
  let pattern := ".*/(" ++ "|".intercalate alternatives.toList ++ ")([.]olean|/.*)"
  try
    let dirs ← (← sp.filterM (·.isDir)).mapM realPathNormalized
    if dirs.isEmpty then return #[]
    -- A link can rename an entire subtree. End with a non-NUL marker on
    -- the first one and discard the whole scan, just as on any find error.
    let args := dirs.toArray.map (·.toString) ++ #["-mindepth", "1",
      "-type", "l", "-printf", "link", "-quit", "-o", "-name", "*.olean",
      "-regextype", "posix-extended", "-regex", pattern, "-print0"]
    let result ← IO.Process.output { cmd := "find", args, env := #[("LC_ALL", some "C")] }
    if result.exitCode == 0 && result.stderr.isEmpty && result.stdout.endsWith "\x00" then
      let paths := (result.stdout.splitOn "\x00").dropLast
      if paths.all (·.startsWith "/") then
        return (paths.toArray.map System.FilePath.mk).filter (·.extension == some "olean")
  catch _ => pure ()
  fallback

unsafe def runReplay : IO Unit := do
  initSearchPath (← findSysroot)
  if let some m ← IO.getEnv "SILMARIL_REPLAY_MODULE" then
    if m.isEmpty then throw <| IO.userError "empty replay module"
    replayFromImports m.toName
    IO.println s!"leanchecker {m}: ok"
  else
    let some text ← IO.getEnv "SILMARIL_REPLAY_TARGETS"
      | throw <| IO.userError "missing replay targets"
    let targets := text.splitOn " " |>.filter (! ·.isEmpty)
    if targets.isEmpty then throw <| IO.userError "empty replay targets"
    let sp ← searchPathRef.get
    let paths ← candidatePaths sp targets
    -- Filter impossible roots in search order. Lean still resolves the file and
    -- checks directory boundaries. Failed hints must never exclude a root.
    let roots ← sp.mapM fun root => do
      let dir ← try pure (← realPathNormalized root).toString catch _ => pure ""
      pure (root, dir)
    let mut available : List Name := []
    for path in paths do
      let candidates ← try
        let full := (← realPathNormalized path).toString
        pure <| roots.filterMap fun (root, dir) => if dir.isPrefixOf full then some root else none
      catch _ => pure sp
      if let some m ← searchModuleNameOfFileName path candidates then
        available := m :: available
    let mut selected : List Name := []
    for target in targets do
      let target := target.toName
      if target.isAnonymous then throw <| IO.userError "anonymous replay target"
      let mut found := false
      for m in available do
        if target.isPrefixOf m then
          selected := selected.insert m
          found := true
      unless found do throw <| IO.userError s!"Could not find any oleans for: {target}"
    for m in selected do IO.println m

end Silmaril.Tools.CompilerExplorer

#eval Silmaril.Tools.CompilerExplorer.runReplay
