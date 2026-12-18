module

public import Lean

/-!
Compare the public declarations in pinned revisions of Neel Krishnaswami's SSA-v2
with a single import in Silmaril. Each checkout uses its own Lean compiler.
Compare closed types, definition values and kernel reduction rules.
-/

open Lean

private instance : ToJson LMVarId := ⟨fun _ => .null⟩
private instance : FromJson LMVarId := ⟨fun _ => .error "unexpected universe metavariable"⟩
deriving instance ToJson, FromJson for Level, Literal, BinderInfo

private inductive Kind where
  | definition
  | theoremDecl
  | inductiveDecl (params indices : Nat) (ctors : List String)
  | ctor (parent : String) (index params fields : Nat)
  | recursor (parents : List String) (params indices motives minors : Nat)
      (k : Bool) (rules : List (String × Nat))
  deriving BEq, ToJson, FromJson

private def kind (c : ConstantInfo) : IO Kind :=
  match c with
  | .defnInfo _ => pure .definition
  | .thmInfo _ => pure .theoremDecl
  | .inductInfo d => pure (.inductiveDecl d.numParams d.numIndices (d.ctors.map (·.toString)))
  | .ctorInfo d => pure (.ctor d.induct.toString d.cidx d.numParams d.numFields)
  | .recInfo d => pure (.recursor (d.all.map (·.toString)) d.numParams d.numIndices
      d.numMotives d.numMinors d.k (d.rules.map fun r => (r.ctor.toString, r.nfields)))
  | _ => throw <| IO.userError s!"Unexpected kind of {c.name}"

/-- A node references only earlier nodes. Local names and metadata are immaterial. -/
private inductive Node where
  | var (i : Nat)
  | const (n : String) (us : List Level)
  | proj (n : String) (field arg : Nat)
  | sort (u : Level)
  | lit (v : Literal)
  | app (f x : Nat)
  | pi (domain body : Nat) (info : BinderInfo)
  | lam (domain body : Nat) (info : BinderInfo)
  | letE (domain value body : Nat) (nondep : Bool)
  deriving ToJson, FromJson

private structure Decl where
  name : String
  line : Nat
  kind : Kind
  levels : List Name
  sig : Nat
  value : Option Nat
  reductions : List Nat
  deriving ToJson, FromJson

private inductive Row where
  | sourceFile (name : String)
  | node (expr : Node)
  | decl (data : Decl)
  deriving ToJson, FromJson

private def emit (row : Row) : IO Unit := IO.println (toJson row).compress

private structure ExportState where
  nodes : Std.HashMap ExprStructEq Nat := {}
  written : NameHashSet := {}
  refs : NameHashSet := {}

private abbrev Write := StateT ExportState IO

private def refer (n : Name) : Write Unit :=
  modify fun s => { s with refs := s.refs.insert n }

private partial def encode (e : Expr) : Write Nat := do
  if let .mdata _ x := e then return ← encode x
  if let some i := (← get).nodes[ExprStructEq.mk e]? then return i
  let node : Node ← match e with
    | .bvar i => pure (.var i)
    | .const n us => do refer n; pure (.const n.toString us)
    | .proj n i x => do refer n; pure (.proj n.toString i (← encode x))
    | .sort u => pure (.sort u)
    | .lit v => pure (.lit v)
    | .app f x => pure (.app (← encode f) (← encode x))
    | .forallE _ t b k => pure (.pi (← encode t) (← encode b) k)
    | .lam _ t b k => pure (.lam (← encode t) (← encode b) k)
    | .letE _ t v b k => pure (.letE (← encode t) (← encode v) (← encode b) k)
    | _ => throw <| IO.userError "Open expression"
  let i := (← get).nodes.size
  emit (.node node)
  modify fun s => { s with nodes := s.nodes.insert (ExprStructEq.mk e) i }
  return i

-- Generated helpers can move or change arity between Lean versions.
private partial def expand (env : Environment) (e : Expr) : Expr :=
  e.replace fun x => do
    let .const n us := x.getAppFn | none
    guard (n.isInternal || n.toString.contains ".match_")
    let c ← env.find? n
    let idx ← env.getModuleIdxFor? n
    guard (env.header.moduleNames[idx.toNat]!.getRoot == `SSA)
    let body ← c.value? true
    let v := body.instantiateLevelParams c.levelParams us
    some (expand env (mkAppN v x.getAppArgs).headBeta)

private def writeConstant (env : Environment) (c : ConstantInfo) (line : Nat) : Write Unit := do
  let sig ← encode (expand env c.type)
  let mut reductions := []
  let mut value := none
  match c with
  | .defnInfo d => value := some (← encode (expand env d.value))
  | .inductInfo d => d.ctors.forM refer
  | .ctorInfo d => refer d.induct
  | .recInfo d =>
    d.all.forM refer
    reductions ← d.rules.mapM fun r => do
      refer r.ctor
      encode (expand env r.rhs)
  | _ => pure ()
  emit (.decl ⟨c.name.toString, line, ← kind c, c.levelParams, sig, value, reductions⟩)
  modify fun s => { s with written := s.written.insert c.name }

/-- Look up ranges in the declaring file. Some theorem names occur in two files. -/
private def writeDecls (env : Environment) : Write Unit := do
  for m in env.header.modules, data in env.header.moduleData do
    unless m.module.getRoot == `SSA do continue
    emit (.sourceFile m.module.toString)
    let idx := (env.getModuleIdx? m.module).get!
    let mut lines : NameMap Nat := {}
    for (n, loc) in declRangeExt.getModuleEntries env idx .server do
      if !n.isInternal then lines := lines.insert n loc.selectionRange.pos.line
    for c in data.constants do
      let some line := lines.find? c.name | continue
      writeConstant env c line

/-- These two generated inductives and their constructors have no compiler source range. -/
private def writeRules (env : Environment) (expected : Nat) : Write Unit := do
  let owner := `SSA.Generic.Calculus.Conc.MetaRules
  emit (.sourceFile owner.toString)
  for name in [`SSA.Ref.CDerOn, `SSA.Ref.CStep] do
    let some (.inductInfo d) := env.find? name | throw <| IO.userError s!"Expected inductive {name}"
    unless d.ctors.length == expected do throw <| IO.userError s!"Rule count changed for {name}"
    for n in name :: d.ctors do
      let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
      unless env.getModuleIdxFor? n == env.getModuleIdx? owner do
        throw <| IO.userError s!"Unexpected module for {n}"
      writeConstant env c 0

/-- Close the comparison over SSA references left after expansion, including projections.
An unexpected kind is an error. Constants supplied by Lean and its libraries are external. -/
private def writeAll (env : Environment) (rules : Option Nat) : Write Unit := do
  writeDecls env
  if let some expected := rules then writeRules env expected
  repeat
    let refs := (← get).refs
    if refs.isEmpty then break
    modify fun s => { s with refs := {} }
    for n in refs.toList do
      if (← get).written.contains n then continue
      let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No module for {n}"
      let mod := env.header.moduleNames[i.toNat]!
      unless mod.getRoot == `SSA do continue
      let some c := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
      emit (.sourceFile mod.toString)
      writeConstant env c 0

private abbrev Renames := Std.HashMap Name Name

-- Internal matcher names can contain both numeric and escaped components.
private def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part =>
    match part.toNat? with
    | some i => .num acc i
    | none => .str acc ((part.dropPrefix "«").dropSuffix "»").toString) .anonymous

/-- Use the longest component prefix in the newest layer that mentions a name. -/
private def rename? (names : Renames) (n : Name) : Option Name :=
  match names[n]? with
  | some m => some m
  | none => match n with
    | .anonymous => none
    | .num p i => (rename? names p).map (Name.num · i)
    | .str p s => (rename? names p).map (Name.str · s)

private def loadNames (path : String) : IO Renames := do
  let mut names : Renames := {}
  for row in ← IO.FS.lines path do
    let [src, dst] := row.splitOn "\t" | throw <| IO.userError s!"Invalid row {row}"
    let n := parseName src
    if names.contains n then throw <| IO.userError s!"Duplicate source name {n}"
    names := names.insert n (parseName dst)
  return names

private def decode (get : String → Name) (nodes : Array Expr) : Node → Expr
  | .var i => .bvar i
  | .const n us => .const (get n) us
  | .proj n i x => .proj (get n) i nodes[x]!
  | .sort u => .sort u
  | .lit v => .lit v
  | .app f x => .app nodes[f]! nodes[x]!
  | .pi t b k => .forallE `x nodes[t]! nodes[b]! k
  | .lam t b k => .lam `x nodes[t]! nodes[b]! k
  | .letE t v b k => .letE `x nodes[t]! nodes[v]! nodes[b]! k

private def translateKind (get : String → Name) : Kind → Kind
  | .inductiveDecl p i cs => .inductiveDecl p i (cs.map (fun n => (get n).toString))
  | .ctor n i p f => .ctor (get n).toString i p f
  | .recursor ns p i m a k rs =>
    .recursor (ns.map fun n => (get n).toString) p i m a k
      (rs.map fun (n, f) => ((get n).toString, f))
  | k => k

/-- Records and their projections have parent fields. Consumers keep the earlier flat types. -/
private def grouped (env : Environment) (n : Name) : Option (Name × Name) := do
  for (flat, nested) in [(`SSA.Designated.Ref.ThrModel, `SSA.Designated.Ref.NamedThrModel),
                         (`SSA.RAV.Over, `SSA.RAV.OverErasure)] do
    if flat.isPrefixOf n && (env.find? (n.replacePrefix flat nested)).isSome then
      return (flat, nested)
  none

private def regroup (flat nested : Name) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => if flat.isPrefixOf n then some (.const (n.replacePrefix flat nested) us)
                     else none
    | .proj n i a => if n == flat then some (.proj nested i a) else none
    | _ => none

private def binders : Expr → List BinderInfo
  | .forallE _ _ b k => k :: binders b
  | .mdata _ b => binders b
  | _ => []

private def compareExpr (env : Environment) (x y : Expr) : String := Id.run do
  if x == y then return "same"
  match Kernel.check env {} x with
  | .error _ => return "untyped"
  | .ok _ => if Kernel.isDefEqGuarded env {} x y then return "defeq" else return "different"

private def checkDecl (env visible : Environment) (get : String → Name)
    (nodes : Array Expr) (file : String) (d : Decl) : IO (Name × Bool) := do
  let record := grouped env (get d.name)
  let target := fun name => match record with
    | some (flat, nested) => (get name).replacePrefix flat nested
    | none => get name
  let n := target d.name
  let some c := env.find? n | throw <| IO.userError s!"Missing {n} for {d.name}"
  let mod := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
  let inst := fun (e : Expr) =>
    let e := if d.levels == c.levelParams then e
             else e.instantiateLevelParams d.levels (c.levelParams.map Level.param)
    match record with
    | some (flat, nested) => regroup flat nested e
    | none => e
  let typ := inst nodes[d.sig]!
  let k ← kind c
  -- Four auxiliary equation lemmas live with the proofs. Never relax
  -- public visibility for a ranged declaration or a rule constructor.
  let auxiliaryProof := d.line == 0 && k == .theoremDecl && (`Silmaril.Proofs.SSA).isPrefixOf mod
  let exported := (visible.find? n).isSome && (`Silmaril.SSA).isPrefixOf mod
  let test :=
    if !(exported || auxiliaryProof) then "hidden"
    else if translateKind target d.kind != k then "kind"
    else if d.levels.length != c.levelParams.length then "levels"
    else if binders typ != binders c.type then "binders"
    else compareExpr env typ c.type
  let value := fun i : Nat =>
    let v := inst nodes[i]!
    if record.isSome then v else v.replace fun x => match x with
      | .const `SSA.Designated.Ref.ThrModel.mk us => some (.const `SSA.Designated.Ref.ThrModel.ofNames us)
      | .const `SSA.RAV.Over.mk us => some (.const `SSA.RAV.Over.ofErasure us)
      | _ => none
  let body := match d.value, c.value? with
    | some i, some v =>
      let x := value i
      if d.name == "SSA.SC.Std.tacticLg_simp_" && x.isAppOfArity ``ParserDescr.node 3 &&
          Kernel.isDefEqGuarded env {} x.getAppArgs[0]! (toExpr (parseName d.name)) then
        let translated := mkAppN x.getAppFn (x.getAppArgs.set! 0 (toExpr n))
        if ["same", "defeq"].contains (compareExpr env translated v) then "parser"
        else "different"
      else compareExpr env x v
    | some _, none => "missing"
    | none, _ =>
      if let .recInfo r := c then
        if d.reductions.map (fun i => inst nodes[i]!) == r.rules.map (·.rhs) then "recursor"
        else "reductions"
      else if c.isDefinition then "missing" else "-"
  IO.println s!"{file}\t{d.line}\t{d.name}\t{mod}\t{n}\t{test}\t{body}"
  return (n, ["same", "defeq"].contains test &&
    ["-", "same", "defeq", "parser", "recursor"].contains body)

private def verify (strict : Bool) (path : String) (maps roots : List String)
    (counts : Nat × Nat × Nat := (911, 20911, 20919)) : IO Unit := do
  let inputs := roots.toArray.map fun r => ({module := r.toName} : Import)
  let env ← importModules inputs {} (level := .private)
  let visible ← importModules inputs {} (level := .exported)
  let names ← maps.reverse.mapM loadNames
  let get := fun s =>
    let n := parseName s
    (names.findSome? (fun m => rename? m n)).getD n
  let mut nodes : Array Expr := #[]
  let mut file := ""
  let mut files : NameHashSet := {}
  let mut decls : NameHashSet := {}
  let mut targets : Std.HashMap Name String := {}
  let mut count := 0
  let mut errors := 0
  let stream ← IO.FS.Handle.mk path .read
  repeat
    let ln ← stream.getLine
    if ln.isEmpty then break
    let row : Row ← IO.ofExcept (Json.parse ln >>= fromJson?)
    match row with
    | .sourceFile s => file := s; files := files.insert s.toName
    | .node n => nodes := nodes.push (decode get nodes n)
    | .decl d =>
      count := count + 1
      decls := decls.insert (parseName d.name)
      let (n, ok) ← checkDecl env visible get nodes file d
      if let some other := targets[n]? then
        unless other == d.name do throw <| IO.userError s!"{other} and {d.name} both map to {n}"
      targets := targets.insert n d.name
      unless ok do errors := errors + 1
  unless (files.size, decls.size, count) == counts && (!strict || errors == 0) do
    throw <| IO.userError s!"{errors} mismatches among {count} occurrences of {decls.size} names in {files.size} modules"

/-- Trace references through signatures, constructors and definition bodies.
Theorem proof terms do not determine the meaning of a proposition. -/
private def dependencies (env : Environment) : IO Unit := do
  for m in env.header.modules, data in env.header.moduleData do
    unless m.module.getRoot == `SSA do continue
    for c in data.constants do
      let deps := match c with
        | .inductInfo d => d.ctors.toArray
        | .defnInfo d => d.value.getUsedConstants
        | _ => #[]
      IO.println <| String.intercalate "\t" (c.name.toString ::
        ((deps ++ c.type.getUsedConstants).toList.map (·.toString)))

/-- Later editions add one name map per source pin. The remaining
arguments select the public imports. -/
private def verifyLayers (path : String) (args : List String) (nMaps : Nat)
    (counts : Nat × Nat × Nat) : IO Unit := do
  unless args.length > nMaps do
    throw <| IO.userError s!"Expected {nMaps} name maps and at least one import."
  verify true path (args.take nMaps) (args.drop nMaps) counts

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let source := importModules #[{module := `SSA}] {} (level := .private)
  match args with
  | ["export"] => (writeAll (← source) (some 112)).run' {}
  | ["export-113"] | ["export-1eb1e67f"] => (writeAll (← source) (some 113)).run' {}
  | ["export-fixture"] => (writeAll (← source) none).run' {}
  | ["dependencies"] => dependencies (← source)
  | "verify" :: path :: base :: roots => verify true path [base] roots
  | "verify-1d6c8bd4" :: path :: base :: roots => verify true path [base] roots (899, 20826, 20833)
  | "verify-a743ddf4" :: path :: base :: shared :: early :: roots
  | "verify-48b69ab8" :: path :: base :: shared :: early :: roots =>
    verify true path [base, shared, early] roots (911, 20918, 20926)
  | "verify-f103e7f4" :: path :: base :: first :: roots =>
    verify true path [base, first] roots (916, 20996, 21004)
  | "verify-dc3d3179" :: path :: base :: first :: last :: roots =>
    verify true path [base, first, last] roots (926, 21239, 21247)
  | "verify-1eb1e67f" :: path :: base :: first :: last :: roots =>
    verify true path [base, first, last] roots (927, 21251, 21259)
  | "verify-93091d3d" :: path :: args => verifyLayers path args 4 (927, 21254, 21262)
  | "verify-c89fc0e2" :: path :: args => verifyLayers path args 5 (929, 21262, 21270)
  | "verify-75aa5910" :: path :: args => verifyLayers path args 6 (930, 21265, 21273)
  | "verify-2a3fbcd1" :: path :: args => verifyLayers path args 7 (933, 21367, 21375)
  | "verify-35c1ddb8" :: path :: args => verifyLayers path args 8 (938, 21479, 21487)
  | "verify-4648594c" :: path :: args => verifyLayers path args 9 (938, 21480, 21488)
  | "verify-292a0645" :: path :: args => verifyLayers path args 10 (953, 21548, 21556)
  | "verify-2e3b0cdc" :: path :: args => verifyLayers path args 11 (956, 21602, 21610)
  | "verify-dd41cec8" :: path :: args => verifyLayers path args 12 (958, 21718, 21726)
  | "verify-6807f849" :: path :: args => verifyLayers path args 13 (960, 21784, 21792)
  | "verify-710257e1" :: path :: args => verifyLayers path args 14 (960, 21789, 21797)
  | "verify-9a240ab8" :: path :: args => verifyLayers path args 15 (962, 21855, 21863)
  | "verify-c5ae4fbf" :: path :: args => verifyLayers path args 16 (964, 21873, 21881)
  | "verify-5da8f37b" :: path :: args => verifyLayers path args 17 (965, 21875, 21883)
  | "verify-c314fd3e" :: path :: args => verifyLayers path args 18 (966, 21882, 21890)
  | "verify-e4af7af9" :: path :: args => verifyLayers path args 19 (971, 21955, 21963)
  | "verify-eacde6ef" :: path :: args => verifyLayers path args 20 (974, 21980, 21988)
  | "verify-79f482db" :: path :: args => verifyLayers path args 21 (975, 21996, 22004)
  | "verify-85664de6" :: path :: args => verifyLayers path args 22 (975, 22001, 22009)
  | "verify-12a1dcfa" :: path :: args => verifyLayers path args 23 (977, 22010, 22018)
  | "verify-e0e5f17e" :: path :: args => verifyLayers path args 24 (977, 22011, 22019)
  | "verify-c44d1a9d" :: path :: args => verifyLayers path args 25 (977, 22012, 22020)
  | "verify-2d0080c6" :: path :: args => verifyLayers path args 26 (985, 22194, 22202)
  | "verify-77bedd6d" :: path :: args => verifyLayers path args 27 (985, 22195, 22203)
  | "verify-4e6bef02" :: path :: args => verifyLayers path args 28 (988, 22213, 22221)
  | ["verify-fixture", path, base, root] => verify true path [base] [root] (1, 8, 8)
  | ["verify-fixture", path, base, next, root] => verify true path [base, next] [root] (1, 8, 8)
  | "report" :: path :: base :: roots => verify false path [base] roots
  | _ => throw <| IO.userError "Unknown comparison command. See tests/ssa/cumulative/README.md."
