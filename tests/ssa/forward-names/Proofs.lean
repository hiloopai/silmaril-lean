module

import Lean
import Lean.Util.FoldConsts

/-! Offline expression comparison of the split and unsplit adaptations of Neel Krishnaswami's proofs. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiForwardNames
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiForwardNames
private def user (n : Name) := (privateToUserName? n).getD n
private def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

private def deproof : Name → Name
  | .str p s => .str (deproof p) (if s.startsWith "proof_" then (s.drop 6).toString else s)
  | .num p i => .num (deproof p) i
  | n => n

private def norm (f : Name → Name) : Expr → Expr
  | .forallE n t b i => .forallE n.eraseMacroScopes (norm f t) (norm f b) i
  | .lam n t b i => .lam n.eraseMacroScopes (norm f t) (norm f b) i
  | .app a x => .app (norm f a) (norm f x)
  | .letE n t v b d => .letE n.eraseMacroScopes (norm f t) (norm f v) (norm f b) d
  | .mdata _ b => norm f b
  | .proj n i e => .proj (f n) i (norm f e)
  | .const n us => mkConst (f n) us
  | e => e

private def change (f : Name → Name) (v : Expr) : Expr :=
  v.replace fun e => match e with
    | .const n us => some (mkConst (f n) us)
    | .proj n i a => some (.proj (f n) i (norm f a))
    | _ => none

private def values (f : Name → Name) (a c : ConstantInfo) : Bool :=
  match a,c with
  | .defnInfo x, .defnInfo y => x.safety == y.safety && x.value == change f y.value
  | .thmInfo x, .thmInfo y =>
    x.value == change f y.value
  | .inductInfo x, .inductInfo y =>
    x == { y with toConstantVal := x.toConstantVal, all := y.all.map f, ctors := y.ctors.map f }
  | .ctorInfo x, .ctorInfo y => x == { y with toConstantVal := x.toConstantVal, induct := f y.induct }
  | .recInfo x, .recInfo y =>
    let rules := y.rules.map fun r => { r with ctor := f r.ctor, rhs := change f r.rhs }
    x == { y with toConstantVal := x.toConstantVal, all := y.all.map f, rules }
  | _,_ => false

private def isNew (m : Name) : Bool :=
  [api, impl, `Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread,
    `Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Thread].any (·.isPrefixOf m)

private def records (env : Environment) (accept : Name → Bool) : Array ConstantInfo := Id.run do
  let mut cs := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if accept m.module then cs := cs ++ data.constants
  return cs

private def key (n : Name) : Name := Id.run do
  let old := deproof (user n)
  unless isPrivateName n do return old
  -- Private declarations are local to a source module.
  let name := n.components.takeWhile fun part => part != Name.num .anonymous 0
  let mut m := name.foldl (· ++ ·) .anonymous
  if (`_private.Silmaril.Proofs.SSA).isPrefixOf m then
    m := (m.replacePrefix `_private.Silmaril.Proofs.SSA `_private.Silmaril.SSA) ++ `Thms
  return Name.num m 0 ++ old

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [raw, order, list] := args | throw <| IO.userError "Reference, order, module list"
  let env ← importModules #[{module := order.toName}] {} (level := .private)
  let cs := records env isNew
  searchPathRef.set (System.FilePath.mk raw :: (← searchPathRef.get))
  let ms := (← IO.FS.lines list).filter fun s => !s.contains "Comparison"
  let ref ← importModules (ms.map fun name => ({module := name.toName} : Import)) {} (level := .private)
  let before := records ref isNew
  let mut index : NameMap ConstantInfo := {}
  for c in before do
    if let some prev := index.find? c.name then
      unless prev == c do throw <| IO.userError s!"Duplicate {c.name}"
    index := index.insert c.name c
  let mut ren : NameMap Name := {}
  for c in cs do ren := ren.insert c.name (key c.name)
  -- The module system numbers lifted simp terms by local occurrence.
  -- Identify them by type within the same theorem, and compare their bodies below.
  for c in cs do
    let name := key c.name
    if !isPrivateName c.name then continue
    let leaf := name.getString!
    if (leaf.startsWith "_simp_" || leaf.startsWith "match_1_") then
      let ty := norm (fun n => (ren.find? n).getD n) c.type
      let choices := before.filter fun a => name.getPrefix == a.name.getPrefix &&
        (norm id a.type).equal ty
      if choices.size == 1 then ren := ren.insert c.name choices[0]!.name
    if (`SSA.Pool.MvLbl.instSMul.match_1).isPrefixOf (user c.name) && !index.contains name then
      let some a := before.find? (fun a => user c.name == user a.name && c.type == a.type)
        | throw <| IO.userError s!"Unmatched generated helper {c.name}"
      ren := ren.insert c.name a.name
  let f := fun n => (ren.find? n).getD n
  let mut seen : NameHashSet := {}
  let mut bad := 0
  let mut forwards := 0
  for c in cs do
    let name := f c.name
    let some a := index.find? name | do
      IO.println s!"Extra {c.name} -> {name}"
      bad := bad+1
      continue
    let proof := c.name.getPrefix ++ Name.mkSimple ("proof_" ++ c.name.getString!)
    if c.isTheorem && ren.contains proof then
      unless (c.value? true).map Expr.eta == some (mkConst proof (c.levelParams.map mkLevelParam)) &&
          c.type == change f (← get env proof).type do
        throw <| IO.userError s!"Invalid forwarding proof {c.name}"
      forwards := forwards+1
      continue
    seen := seen.insert name
    unless a.levelParams == c.levelParams && (norm id a.type).equal (norm f c.type) do
      IO.println s!"Type {name}"
      bad := bad+1
    unless values f a c do
      IO.println s!"Value {name}"
      bad := bad+1
  for (n,_) in index.toList do
    unless seen.contains n do
      IO.println s!"Missing {n}"
      bad := bad+1
  IO.println s!"{order} {cs.size} split, {before.size} unsplit, {index.size} unique, {forwards} forwarders."
  unless bad == 0 && forwards == 169 do throw <| IO.userError s!"{bad} differences"
