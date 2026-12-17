module

import Lean

/-!
# Compare the pinned fix-unif-N declarations across toolchains

Silmaril client for Neel Krishnaswami’s *ssa-v2* at `952a19cc`, 17 December 2026.
Run in either project. Append `--with-support` for the public lemma added at `49fd2e6a`.
See `docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md`.
-/

open Lean

/-- Translate only the source names used by these expressions. -/
private def target (n : Name) : Name := Id.run do
  if n == `Union.union then return `Max.max
  if n == `Finset.instUnion then return `Finset.instMax
  if n == `SSA.Sig.Des then return `SSA.Sig.BaseDes
  if [`SSA.SC.CEffReg, `SSA.SC.CValidRegT, `SSA.SC.EffSem].contains n then
    return n.replacePrefix `SSA.SC `SSA.Designated.SC
  for root in [`CAssn, `CTm, `Interpretation, `LTyR, `Model, `SafeRel, `ThrModel, `postD, `scRuns] do
    if (`SSA.Ref ++ root).isPrefixOf n then
      return n.replacePrefix `SSA.Ref `SSA.Designated.Ref
  return n.replacePrefix `SSA.SC.Pool `SSA.Pool

/-- Keep universes, binder kinds and de Bruijn indices. Ignore metadata and bound variable names. -/
private partial def encode (rename : Name → Name) (x : Expr) : Except String Json := do
  let go := encode rename
  match x with
  | .mdata _ e => go e
  | .bvar i => return toJson i
  | .const n us => return toJson ("const", toString (rename n), reprStr us)
  | .sort u => return toJson ("sort", reprStr u)
  | .app f a => return Json.arr #[← go f, ← go a]
  | .forallE _ t b k => return Json.arr #[.str "forall", .str (reprStr k), ← go t, ← go b]
  | .lam _ t b k => return Json.arr #[.str "lam", .str (reprStr k), ← go t, ← go b]
  | _ => throw "unexpected expression in a fix-unif-N signature"

public def main (args : List String) : IO Unit := do
  let mode :: table :: extra := args
    | throw <| IO.userError "Expected source|port and path to name table"
  unless extra.isEmpty || extra == ["--with-support"] do
    throw <| IO.userError "Only --with-support may follow the name table"
  let (root, rename) ← match mode with
    | "source" => pure (`SSA.SC.Thread.PoolUnifEqRuns, target)
    | "port" => pure (`Silmaril.SSA.KrishnaswamiFixUnifRuns.Thms, id)
    | _ => throw <| IO.userError "Expected source or port"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root}] {} (level := .private)
  let rows ← IO.FS.lines table
  unless rows.size == 19 do throw <| IO.userError "Expected 18 public declarations"
  let support := "SSA.Ref.supports_dagger_of"
  let rows := if extra.isEmpty then rows else
    rows.push s!"{support}\t{support}\tadded\tSSA.SC.Conc.EqUnifRuns"
  for row in rows[1:] do
    let [src, dst, "added", _] := row.splitOn "\t" | throw <| IO.userError "Malformed row"
    let n := (if mode == "source" then src else dst).toName
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    let emit (kind : String) (x : Expr) : IO Unit := do
      let e ← IO.ofExcept (encode rename x)
      IO.println s!"{src}\t{kind}\t{c.levelParams}\t{e.compress}"
    emit "type" c.type
    if !c.isTheorem then
      let some body := c.value? | throw <| IO.userError s!"Missing body for {n}"
      emit "value" body
