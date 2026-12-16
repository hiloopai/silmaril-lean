module

import Silmaril.SSA.KrishnaswamiMessage.Thms
meta import Lean.Elab.Command

/-! Check Neel Krishnaswami’s SC namespace move against the public name tables. -/

open Lean

universe u

-- The one model constant used outside its source layer is the plain codiagonal.
example {A B : Type u} : (SSA.ContMonad.codiag : (B ⊕ A) ⊕ A → B ⊕ A) =
    Sum.elim id Sum.inr := rfl

-- Substitution acts once, using the longest component prefix.
private meta def lookup (table : NameMap Name) (n : Name) : Name :=
  match table.find? n with
  | some target => target
  | none =>
    match n with
    | .str p s => .str (lookup table p) s
    | .num p i => .num (lookup table p) i
    | .anonymous => .anonymous

private meta def names (keys : List String) : IO (NameMap Name) := do
  let mut table : NameMap Name := {}
  for key in keys do
    let rows ← IO.FS.lines s!"docs/ssa/ssa-v2/{key}-names.tsv"
    for row in rows[1:] do
      let [a, b] := row.splitOn "\t" | throw <| IO.userError s!"Invalid row in {key}"
      table := table.insert a.toName b.toName
  return table

run_cmd do
  let historical ← names ["dec16", "b387", "9ba", "599", "cas", "protocols", "cas-use"]
  let moved ← names ["message"]
  let env ← getEnv
  let sc := (getAliasState env).fold (fun acc n _ =>
    if (`SSA.SC).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  unless sc.size == 3114 do throwError "Expected 3114 SC spellings, found {sc.size}"
  for n in sc do
    let target := lookup historical (lookup moved n)
    unless getAliases env n false == [target] do throwError "Wrong alias for {n}"
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent n)
    unless actual == target do throwError "Wrong resolution for {n}"
  logInfo m!"Resolved all {sc.size} SC names."
