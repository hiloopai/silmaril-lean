module

public import Silmaril.SSA.Krishnaswami9BA.Thms
meta import Lean.Elab.Command

/-!
# Neel Krishnaswami's marked SSA calculus

The default source is `ssa-v2` at `97309f8c929aee0ccab39a114e09bae142cdadc1`.
All its public statements and definitions already have checked implementations
in the preceding umbrella. See `docs/ssa/guides/ssa-krishnaswami-marked.md`.

The Silmaril namespace `SSA.Marked` gives the changed declarations their
source spellings. For example, `SSA.Marked.Ref.CTm` is the marked inductive
type itself. Its constructors, recursor and theorems refer to the same
constants under either name. No definitions, instances or proofs are copied.
-/

-- Use Lean's 'export' mechanism under a different name. Limit automatic
-- exports to public headers of the marked calculus, keeping internals hidden.
open Lean in
run_cmd do
  let mut env ← getEnv
  -- Shared parameters of judgments, models and effects, and the semantic
  -- relation still shared by the old and new term calculi.
  let mut names := #[``SSA.Ref.ModelD16, ``SSA.Ref.ThrModelD16, ``SSA.Ref.SpecsD16,
    ``SSA.Ref.AssnD16, ``SSA.Ref.CAssnD16, ``SSA.Ref.LTyRD16, ``SSA.Ref.CRuleD16,
    ``SSA.Ref.EffSemD16, ``SSA.Ref.EqSemD16, ``SSA.Ref.CTmD16.CSemRel,
    ``SSA.Ref.obsAD16, ``SSA.Ref.regTyD16, ``SSA.Std.sigD16, ``SSA.Std.modelD16,
    ``SSA.Std.thrD16, ``SSA.Std.specsD16, ``SSA.Std.effSemD16, ``SSA.Std.poolEqD16,
    ``SSA.Std.teqEqD16]
  for m in env.header.modules, data in env.header.moduleData do
    unless m.isExported && (`Silmaril.SSA.Krishnaswami9BA).isPrefixOf m.module do continue
    for n in data.constNames do
      unless (`SSA).isPrefixOf n && !n.isInternalDetail do continue
      if n.components.any (fun c => c.getString!.endsWith "9BA") then
        names := names.push n
  for n in names do
    let mut a := `SSA.Marked
    for c in n.components.drop 1 do
      let part := c.getString!
      let stem := if part.endsWith "9BA" || part.endsWith "D16" then
          (part.dropEnd 3).toString else part
      env := env.registerNamespace a
      a := .str a stem
    if env.contains a || (getAliases env a false).any (· != n) then
      throwError "Conflicting export {a} for {n}"
    env := addAlias env a n
  setEnv env
