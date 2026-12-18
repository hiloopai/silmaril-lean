module

import Lean
import Lean.Util.FoldConsts

/-!
Audit Krishnaswami's original SSA import or the joint Silmaril import.
Use private data to follow proofs hidden behind the public interfaces.
-/

open Lean

private def allowed := [`propext, `Classical.choice, `Quot.sound]

private def visit (env : Environment) (root : ConstantInfo) (seen : NameHashSet) :
    IO NameHashSet := do
  let mut seen := seen.insert root.name
  let mut todo := #[root]
  while let some c := todo.back? do
    todo := todo.pop
    if c.isAxiom && !allowed.contains c.name then
      throw <| IO.userError s!"{root.name} transitively uses {c.name}"
    for dep in c.getUsedConstantsAsSet do
      if seen.contains dep then continue
      let some info := env.find? dep | throw <| IO.userError s!"Missing dependency {dep}"
      seen := seen.insert dep
      todo := todo.push info
  return seen

private def includeModule (source : Bool) (m : Name) : Bool :=
  if source then m.getRoot == `SSA
  else (`Silmaril.SSA).isPrefixOf m || (`Silmaril.Proofs.SSA).isPrefixOf m

/-- Include every theorem header of each imported author family. -/
private def checkExports (env : Environment) (additions : List String)
    (nFamilies nHeaders : Nat) : IO Unit := do
  let mut expected ← IO.FS.lines "tests/ssa/cumulative/families.txt"
  for pin in additions do
    expected := expected ++ (← IO.FS.lines s!"tests/ssa/cumulative/families-{pin}.txt")
  let roots := expected.foldl (fun (s : NameHashSet) p => s.insert p.toName) {}
  let mut families : NameHashSet := {}
  for m in env.header.modules do
    if let .str (.str `Silmaril.SSA topic) "Thms" := m.module then
      if topic.startsWith "Krishnaswami" then
        families := families.insert m.module.getPrefix
    -- Some revisions have separate generic, SC and RA roots.
    if let .str parent "Thms" := m.module then
      if roots.contains parent then families := families.insert parent
  let actual := (families.toList.map (·.toString)).toArray.qsort (· < ·)
  unless actual == expected.qsort (· < ·) && families.size == nFamilies do
    throw <| IO.userError "Public families differ from the frozen inventory"
  let headers ← IO.mkRef 0
  for family in families.toList do
    forEachModuleInDir (family.toString.replace "." "/") fun suffix => do
      if suffix.getString! == "Thms" then
        let m := family ++ suffix
        let some idx := env.getModuleIdx? m |
          throw <| IO.userError s!"Header missing from public imports: {m}"
        let imp := env.header.modules[idx.toNat]!
        unless imp.isExported && imp.hasData do
          throw <| IO.userError s!"Header is not publicly imported: {m}"
        headers.modify (· + 1)
  let count ← headers.get
  unless count == nHeaders do throw <| IO.userError s!"Unexpected number of theorem headers: {count}"
  IO.println s!"Checked {count} theorem headers of {families.size} families."

/-- Include client proofs and all their dependencies, even for private examples. -/
private def checkClients (roots : List String) : IO Unit := do
  let modules := roots.map String.toName
  unless modules.eraseDups.length == 42 do throw <| IO.userError "Incomplete client list"
  let inputs := modules.toArray.map fun m => ({ module := m } : Import)
  let env ← importModules inputs {} (level := .private)
  let mut seen : NameHashSet := {}
  for m in modules do
    let some idx := env.getModuleIdx? m | throw <| IO.userError s!"Missing {m}"
    let imp := env.header.modules[idx.toNat]!
    unless imp.hasData && imp.importAll do throw <| IO.userError s!"Missing bodies for {m}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      seen ← visit env c seen
  IO.println s!"Audited {modules.length} clients. Transitive axioms are {allowed.filter seen.contains}."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let "clients" :: roots := args then return ← checkClients roots
  let (root, expected) : Name × (Nat × Nat × Nat) ← match args with
    | ["source-1d6c8bd4"] => pure (`SSA, 899, 36591, 22932)
    | ["source"] => pure (`SSA, 911, 36703, 23021)
    | ["source-a743ddf4"] | ["source-48b69ab8"] => pure (`SSA, 911, 36710, 23025)
    | ["source-f103e7f4"] => pure (`SSA, 916, 36794, 23090)
    | ["source-dc3d3179"] => pure (`SSA, 926, 37205, 23318)
    | ["source-1eb1e67f"] => pure (`SSA, 927, 37217, 23329)
    | ["source-93091d3d"] => pure (`SSA, 927, 37220, 23331)
    | ["source-c89fc0e2"] => pure (`SSA, 929, 37228, 23339)
    | ["source-75aa5910"] => pure (`SSA, 930, 37231, 23342)
    | ["source-2a3fbcd1"] => pure (`SSA, 933, 37389, 23427)
    | ["source-35c1ddb8"] => pure (`SSA, 938, 37664, 23632)
    | ["source-4648594c"] => pure (`SSA, 938, 37667, 23631)
    | ["source-292a0645"] => pure (`SSA, 953, 38928, 24755)
    | ["source-2e3b0cdc"] => pure (`SSA, 956, 39026, 24830)
    | ["source-dd41cec8"] => pure (`SSA, 958, 38730, 24551)
    | ["source-6807f849"] => pure (`SSA, 960, 38827, 24626)
    | ["source-710257e1"] => pure (`SSA, 960, 38839, 24636)
    | ["source-9a240ab8"] => pure (`SSA, 962, 38928, 24679)
    | ["source-c5ae4fbf"] => pure (`SSA, 964, 38951, 24696)
    | ["source-5da8f37b"] => pure (`SSA, 965, 38954, 24699)
    | ["source-c314fd3e"] => pure (`SSA, 966, 39007, 24749)
    | ["source-e4af7af9"] => pure (`SSA, 971, 39127, 24844)
    | ["source-eacde6ef"] => pure (`SSA, 974, 39182, 24891)
    | ["source-79f482db"] => pure (`SSA, 975, 39214, 24897)
    | ["source-85664de6"] => pure (`SSA, 975, 39219, 24898)
    | ["source-12a1dcfa"] => pure (`SSA, 977, 39230, 24907)
    | ["source-e0e5f17e"] => pure (`SSA, 977, 39231, 24908)
    | ["source-c44d1a9d"] => pure (`SSA, 977, 39232, 24909)
    | ["source-2d0080c6"] => pure (`SSA, 985, 39479, 25118)
    | ["source-77bedd6d"] => pure (`SSA, 985, 39480, 25119)
    | ["source-4e6bef02"] => pure (`SSA, 988, 39520, 25155)
    | ["source-e2a996fe"] => pure (`SSA, 988, 39523, 25158)
    | ["source-15c66f83"] => pure (`SSA, 1009, 39679, 25281)
    | ["source-0ec8184a"] => pure (`SSA, 1010, 39672, 25275)
    | ["source-30ccd958"] => pure (`SSA, 1012, 39815, 25358)
    | ["source-cf4d4394"] => pure (`SSA, 1014, 39896, 25383)
    | ["source-f0941925"] => pure (`SSA, 1025, 39953, 25433)
    | ["source-086d6bf5"] => pure (`SSA, 1026, 40004, 25484)
    | ["source-96c4f21a"] => pure (`SSA, 1026, 40016, 25496)
    | ["source-13afee2b"] => pure (`SSA, 1045, 40180, 25624)
    | ["source-3d458426"] => pure (`SSA, 1046, 40206, 25649)
    | ["source-f590ad4c"] => pure (`SSA, 1046, 40199, 25642)
    | ["joint"] => pure (`Silmaril.SSA.Krishnaswami2cf150ea.Thms, 7082, 129513, 92508)
    | ["joint-1eb1e67f"] => pure (`Silmaril.SSA.Krishnaswami1eb1e67f.Thms, 7604, 134538, 95600)
    | ["joint-93091d3d"] => pure (`Silmaril.SSA.Krishnaswami93091d3d.Thms, 7613, 134703, 95705)
    | ["joint-2a3fbcd1"] => pure (`Silmaril.SSA.Krishnaswami2a3fbcd1.Thms, 7634, 135061, 95932)
    | ["joint-4648594c"] => pure (`Silmaril.SSA.Krishnaswami4648594c.Thms, 7676, 135891, 96584)
    | ["joint-292a0645"] => pure (`Silmaril.SSA.Krishnaswami292a0645.Thms, 7736, 137924, 98424)
    | ["joint-2e3b0cdc"] => pure (`Silmaril.SSA.Krishnaswami2e3b0cdc.Thms, 7746, 138060, 98536)
    | ["joint-6807f849"] => pure (`Silmaril.SSA.Krishnaswami6807f849.Thms, 7809, 140124, 100415)
    | ["joint-710257e1"] => pure (`Silmaril.SSA.Krishnaswami710257e1.Thms, 7869, 141571, 101747)
    | ["joint-c314fd3e"] => pure (`Silmaril.SSA.KrishnaswamiC314fd3e.Thms, 7891, 141856, 101962)
    | ["joint-e4af7af9"] => pure (`Silmaril.SSA.KrishnaswamiE4af7af9.Thms, 7910, 142171, 102239)
    | ["joint-eacde6ef"] => pure (`Silmaril.SSA.KrishnaswamiEacde6ef.Thms, 7922, 142256, 102316)
    | ["joint-4e6bef02"] => pure (`Silmaril.SSA.Krishnaswami4e6bef02.Thms, 8007, 143139, 103076)
    | ["joint-f590ad4c"] => pure (`Silmaril.SSA.KrishnaswamiF590ad4c.Thms, 8736, 149281, 108395)
    | _ => throw <| IO.userError "Unknown audit command. See tests/ssa/cumulative/README.md."
  let source := root == `SSA
  let inputs : Array Import := #[{module := root}]
  unless source do
    let env ← importModules inputs {} (level := .exported)
    if args == ["joint"] then checkExports env [] 79 2924
    else if args == ["joint-93091d3d"] then
      checkExports env ["1eb1e67f", "93091d3d"] 102 3205
    else if args == ["joint-2a3fbcd1"] then
      checkExports env ["1eb1e67f", "93091d3d", "2a3fbcd1"] 106 3217
    else if args == ["joint-4648594c"] then
      checkExports env ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c"] 109 3237
    else if args == ["joint-292a0645"] then
      checkExports env ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645"] 111 3263
    else if args == ["joint-2e3b0cdc"] then
      checkExports env ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645", "2e3b0cdc"] 113 3268
    else if args == ["joint-6807f849"] then
      checkExports env
        ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645", "2e3b0cdc", "6807f849"] 115 3296
    else if args == ["joint-710257e1"] then
      checkExports env
        ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645", "2e3b0cdc", "6807f849",
         "710257e1"] 117 3324
    else if args == ["joint-c314fd3e"] then
      checkExports env
        ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645", "2e3b0cdc", "6807f849",
         "710257e1", "c314fd3e"] 119 3334
    else if args == ["joint-e4af7af9"] then
      checkExports env
        ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645", "2e3b0cdc", "6807f849",
         "710257e1", "c314fd3e", "e4af7af9"] 121 3343
    else if args == ["joint-eacde6ef"] then
      checkExports env
        ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645", "2e3b0cdc", "6807f849",
         "710257e1", "c314fd3e", "e4af7af9", "eacde6ef"] 123 3348
    else if args == ["joint-4e6bef02"] then
      checkExports env
        ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645", "2e3b0cdc", "6807f849",
         "710257e1", "c314fd3e", "e4af7af9", "eacde6ef", "4e6bef02"] 128 3383
    else if args == ["joint-f590ad4c"] then
      checkExports env
        ["1eb1e67f", "93091d3d", "2a3fbcd1", "4648594c", "292a0645", "2e3b0cdc", "6807f849",
         "710257e1", "c314fd3e", "e4af7af9", "eacde6ef", "4e6bef02", "f590ad4c"] 138 3705
    else checkExports env ["1eb1e67f"] 100 3201
  let env ← importModules inputs {} (level := .private)
  let mut seen : NameHashSet := {}
  let mut count := 0
  let mut thms := 0
  let mut files := 0
  for m in env.header.modules, data in env.header.moduleData do
    if !includeModule source m.module then continue
    if !m.hasData || !m.importAll then throw <| IO.userError s!"Missing bodies for {m.module}"
    if (`Silmaril.SSA).isPrefixOf m.module then
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throw <| IO.userError s!"{m.module} exposes {dep.module}"
    files := files + 1
    for c in data.constants do
      seen ← visit env c seen
      count := count + 1
      if c.isTheorem then thms := thms + 1
  IO.println s!"Audited {count} constants ({thms} theorems) in {files} modules."
  unless (files, count, thms) == expected do
    throw <| IO.userError "Unexpected audit inventory"
  IO.println s!"Transitive axioms are {allowed.filter seen.contains}."
