module

public import Lean
import Lean.Util.FoldConsts

/-! Compare Neel Krishnaswami's elaborated declarations across the two Lean
toolchains. This executable exports data only. The separate replay checks proofs. -/

open Lean

private def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

private def rename (table : NameMap Name) (name : Name) : Name := Id.run do
  let mut k := name
  while !k.isAnonymous do
    if let some n := table.find? k then return name.replacePrefix k n
    k := k.getPrefix
  return name

private instance : ToJson LMVarId := ⟨fun _ => .null⟩
deriving instance ToJson for Level, Literal, BinderInfo

private partial def encode (f : Name → Name) (e : Expr) : IO Json := do
  let node (tag : String) (data : Array Json) := Json.arr (#[toJson tag] ++ data)
  match e with
  | .bvar i => return node "var" #[toJson i]
  | .const n us => return node "const" #[toJson (f n), toJson us]
  | .sort u => return node "sort" #[toJson u]
  | .proj n i a => return node "proj" #[toJson (f n), toJson i, ← encode f a]
  | .app a b => return node "app" #[← encode f a, ← encode f b]
  | .lit l => return node "lit" #[toJson l]
  | .forallE _ a b k => return node "pi" #[toJson k, ← encode f a, ← encode f b]
  | .lam _ a b k => return node "lam" #[toJson k, ← encode f a, ← encode f b]
  | .letE _ a v b d => return node "let" #[toJson d, ← encode f a, ← encode f v, ← encode f b]
  | .mdata _ x => encode f x
  | _ => throw <| IO.userError "Not a closed term"

private def params : Expr → List Name
  | .forallE n _ b _ => n.eraseMacroScopes :: params b
  | _ => []

-- Lean 4.34 applies the recursor. The pinned nightly projects the fields.
-- Compare both eliminators to a common, type-checked recursor application.
private def bind (ty body : Expr) : Expr :=
  match ty with
  | .forallE n a b k => .lam n a (bind b body) k
  | _ => body

private def eliminator (env : Environment) (v : DefinitionVal) : IO Expr := do
  if v.name.getString! == "_flat_ctor" then return v.value
  let arity := (params v.type).length
  let args := (List.range arity).reverse.dropLast.dropLast ++ [0, 1]
  let recursor := mkConst (v.name.getPrefix ++ `rec) (v.levelParams.map Level.param)
  let value := bind v.type (mkAppN recursor (args.map mkBVar).toArray)
  let .ok ty := Kernel.check env {} value
    | throw <| IO.userError s!"Ill-typed eliminator for {v.name}"
  unless Kernel.isDefEqGuarded env {} ty v.type && Kernel.isDefEqGuarded env {} value v.value do
    throw <| IO.userError s!"Unexpected eliminator for {v.name}"
  return value

-- Follow private proof helpers to the first named lazy-pool theorem.
-- A header and its implementation count as the same theorem.
private def uses (env : Environment) (keys : NameMap Name) (orig : Bool)
    (name stem : Name) : IO (List String) := do
  let mut todo := #[name]
  let mut seen : NameHashSet := {}
  let mut found : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some key := keys.find? n then
      unless some key == keys.find? name do
        found := found.insert key
        continue
    let c ← get env n
    unless c.isTheorem || isPrivateName n do continue
    let mod := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    unless n == name || (if orig then mod == `SSA.SC.Thread ++ stem
        else mod == `Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread ++ stem) do continue
    if let some v := c.value? true then todo := todo ++ v.getUsedConstants
  return (found.toList.map (·.toString)).mergeSort (· ≤ ·)

-- A theorem's statement determines its clients. A definition's value and
-- the types of an inductive's constructors also determine its clients.
private def checkImpact (env : Environment) (table : NameMap Name)
    (inventory : String) : IO Unit := do
  let mut expected : NameHashSet := {}
  for line in ← IO.FS.lines inventory do
    let [_, key, kind] := line.splitOn "\t" | throw <| IO.userError line
    unless kind == "helper" || kind == "rec" do expected := expected.insert key.toName
  let mut located : NameHashSet := {}
  let mut users : Std.HashMap Name (List Name) := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless m.module.getRoot == `SSA do continue
    let idx := (env.getModuleIdx? m.module).get!
    for (n, _) in declRangeExt.getModuleEntries env idx .server do
      unless n.isInternal do located := located.insert n
    for c in data.constants do
      let refs := match c with
        | .defnInfo v => v.value.getUsedConstants
        | .inductInfo v => v.ctors.toArray
        | _ => #[]
      for d in refs ++ c.type.getUsedConstants do
        users := users.insert d (c.name :: users.getD d [])
  let mut queue := #[`SSA.SC.Pool.LzSt.shown]
  let mut seen : NameHashSet := {}
  while let some n := queue.back? do
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    queue := queue ++ (users.getD n []).toArray
  unless seen.size == 360 && expected.size == 242 do throw <| IO.userError "Wrong impact count"
  for n in expected.toList do
    unless located.contains n do throw <| IO.userError s!"No source range for {n}"
  for n in located.toList do
    unless seen.contains n == expected.contains n &&
        seen.contains n == (`SSA.Ve2a996fe).isPrefixOf (rename table n) do
      throw <| IO.userError s!"Wrong version or coverage for {n}"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: inventory :: mapping :: lemmas :: imports := args
    | throw <| IO.userError "Expected mode, inventory, mapping, proof boundaries and imports"
  unless ["source", "port"].contains mode && !imports.isEmpty do throw <| IO.userError mode
  let orig := mode == "source"
  let env ← importModules (imports.toArray.map fun s => {module := s.toName}) {} (level := .private)
  let mut table : NameMap Name := {}
  for line in ← IO.FS.lines mapping do
    let [s,t] := line.splitOn "\t" | throw <| IO.userError line
    table := table.insert s.toName t.toName
  if orig then checkImpact env table inventory
  let f := if orig then rename table else id
  let lookup := if orig then id else rename table
  let mut keys : NameMap Name := {}
  for s in ← IO.FS.lines lemmas do
    let n := lookup s.toName
    keys := keys.insert n (f n)
    unless orig do
      keys := keys.insert (n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)) n
  for line in ← IO.FS.lines inventory do
    let [stem,s,kind] := line.splitOn "\t" | throw <| IO.userError line
    let n := lookup s.toName
    let c ← get env n
    if orig && env.getModuleIdxFor? n != env.getModuleIdx? (`SSA.SC.Thread ++ stem.toName) then
      throw <| IO.userError s!"Unexpected source module for {s}"
    let data ← match kind, c with
      | "structure", .inductInfo v | "inductive", .inductInfo v =>
        pure <| toJson (v.numParams, v.numIndices, v.ctors.map f)
      | "ctor", .ctorInfo v => pure <| toJson (f v.induct, v.cidx, v.numParams, v.numFields)
      | "rec", .recInfo v => do
        let rules ← v.rules.mapM fun r => do return toJson (f r.ctor, r.nfields, ← encode f r.rhs)
        pure <| toJson (v.all.map f, v.numParams, v.numIndices, v.numMotives, v.numMinors, v.k, rules)
      | "helper", .defnInfo v => do
        if n.getPrefix.getString! == "LzThr" then encode f v.value
        else encode f (← eliminator env v)
      | "def", .defnInfo v | "abbrev", .defnInfo v | "instance", .defnInfo v => encode f v.value
      | "projection", .thmInfo v => encode f v.value
      | "theorem", .thmInfo _ => do
        if keys.contains n then pure <| toJson (← uses env keys orig n stem.toName) else pure Json.null
      | _, _ => throw <| IO.userError s!"Wrong kind for {s}"
    IO.println <| (toJson (s, f n, kind, c.levelParams, params c.type, ← encode f c.type, data)).compress
