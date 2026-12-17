module

public import Lean

/-!
Compare the public declarations in Neel Krishnaswami's SSA-v2 through 2cf150ea
with a single import in Silmaril. Each checkout uses its own Lean compiler.
Only closed types and definition values cross the version boundary.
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
  deriving BEq, ToJson, FromJson

private def kind (c : ConstantInfo) : IO Kind :=
  match c with
  | .defnInfo _ => pure .definition
  | .thmInfo _ => pure .theoremDecl
  | .inductInfo d => pure (.inductiveDecl d.numParams d.numIndices (d.ctors.map (·.toString)))
  | .ctorInfo d => pure (.ctor d.induct.toString d.cidx d.numParams d.numFields)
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
  deriving ToJson, FromJson

private inductive Row where
  | sourceFile (name : String)
  | node (expr : Node)
  | decl (data : Decl)
  deriving ToJson, FromJson

private def emit (row : Row) : IO Unit := IO.println (toJson row).compress

private abbrev Write := StateT (Std.HashMap ExprStructEq Nat) IO

private partial def encode (e : Expr) : Write Nat := do
  if let .mdata _ x := e then return ← encode x
  if let some i := (← get)[ExprStructEq.mk e]? then return i
  let node : Node ← match e with
    | .bvar i => pure (.var i)
    | .const n us => pure (.const n.toString us)
    | .proj n i x => pure (.proj n.toString i (← encode x))
    | .sort u => pure (.sort u)
    | .lit v => pure (.lit v)
    | .app f x => pure (.app (← encode f) (← encode x))
    | .forallE _ t b k => pure (.pi (← encode t) (← encode b) k)
    | .lam _ t b k => pure (.lam (← encode t) (← encode b) k)
    | .letE _ t v b k => pure (.letE (← encode t) (← encode v) (← encode b) k)
    | _ => throw <| IO.userError "Open expression"
  let i := (← get).size
  emit (.node node)
  modify (·.insert (ExprStructEq.mk e) i)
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

/-- Look up ranges in the declaring file. Eight theorem names occur in two files each. -/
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
      let sig ← encode (expand env c.type)
      let value ← if c.isDefinition then c.value?.mapM (fun v => encode (expand env v)) else pure none
      emit (.decl ⟨c.name.toString, line, ← kind c, c.levelParams, sig, value⟩)

/-- These two generated inductives and their constructors have no compiler source range. -/
private def writeRules (env : Environment) : Write Unit := do
  let owner := `SSA.Generic.Calculus.Conc.MetaRules
  emit (.sourceFile owner.toString)
  for name in [`SSA.Ref.CDerOn, `SSA.Ref.CStep] do
    let some (.inductInfo d) := env.find? name | throw <| IO.userError s!"Expected inductive {name}"
    unless d.ctors.length == 112 do throw <| IO.userError s!"Rule count changed for {name}"
    for n in name :: d.ctors do
      let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
      unless env.getModuleIdxFor? n == env.getModuleIdx? owner do
        throw <| IO.userError s!"Unexpected module for {n}"
      emit (.decl ⟨n.toString, 0, ← kind c, c.levelParams, ← encode (expand env c.type), none⟩)

private abbrev Renames := Std.HashMap Name Name

-- Internal matcher names can contain both numeric and escaped components.
private def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part =>
    match part.toNat? with
    | some i => .num acc i
    | none => .str acc ((part.dropPrefix "«").dropSuffix "»").toString) .anonymous

private def rename (names : Renames) (n : Name) : Name :=
  match names[n]? with
  | some m => m
  | none => match n with
    | .anonymous => .anonymous
    | .num p i => .num (rename names p) i
    | .str p s => .str (rename names p) s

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
  let test :=
    if (visible.find? n).isNone || !(`Silmaril.SSA).isPrefixOf mod then "hidden"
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
    | none, _ => "-"
  IO.println s!"{file}\t{d.line}\t{d.name}\t{mod}\t{n}\t{test}\t{body}"
  return (n, ["same", "defeq"].contains test && ["-", "same", "defeq", "parser"].contains body)

private def verify (strict : Bool) (path map : String) (roots : List String)
    (counts : Nat × Nat × Nat := (911, 20301, 20309)) : IO Unit := do
  let inputs := roots.toArray.map fun r => ({module := r.toName} : Import)
  let env ← importModules inputs {} (level := .private)
  let visible ← importModules inputs {} (level := .exported)
  let names ← loadNames map
  let get := fun s => rename names (parseName s)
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

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let source := importModules #[{module := `SSA}] {} (level := .private)
  match args with
  | ["export"] => (writeDecls (← source)).run' {}
  | ["export-rules"] => (writeRules (← source)).run' {}
  | ["dependencies"] => dependencies (← source)
  | "verify" :: path :: map :: roots => verify true path map roots
  | "verify-1d6c8bd4" :: path :: map :: roots => verify true path map roots (899, 20216, 20223)
  | "verify-rules" :: path :: map :: roots => verify true path map roots (1, 226, 226)
  | "verify-fixture" :: path :: map :: root :: [] => verify true path map [root] (1, 5, 5)
  | "report" :: path :: map :: roots => verify false path map roots
  | _ => throw <| IO.userError "Unknown comparison command. See tests/ssa/cumulative/README.md."
