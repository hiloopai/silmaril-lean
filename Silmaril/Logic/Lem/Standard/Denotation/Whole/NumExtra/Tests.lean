module

import all Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra.Thms
import all Silmaril.Logic.Lem.Library.Numbers.Installation.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Lean.Util.CollectAxioms

/-! # The same Num_extra declarations with and without an implementation -/

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra.Tests
open Core Elaboration Library.Numbers CrossTarget.Scheduled
open scoped Shallow
set_option maxRecDepth 60000

-- The four headers from rems-project/lem 3802cb04, num_extra.lem
-- L16 and L66–76. See NOTICES/Lem/LICENSE.
private def files := lem_files% [
  "num.lem" => "type natural type integer",
  "num_extra.lem" => "open import Num
val naturalOfString : string -> natural
val integerDiv_t : integer -> integer -> integer
val integerRem_t : integer -> integer -> integer
val integerRem_f : integer -> integer -> integer"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def project (isa : Bool) := files.standard (target isa) (by cases isa <;> lem_rfl)
private def b (isa : Bool) := (project isa).development
private def expected := ["naturalOfString", "integerDiv_t", "integerRem_t", "integerRem_f"]

private def absent (isa : Bool) :=
  (sites (b isa).files).filterMap fun a =>
    (header? (target isa) a.install.extension a.scope a.decl a.pub).map (·.name.val)

private theorem missing : absent true = expected ∧ absent false = [] := by constructor <;> lem_rfl

private def present (isa : Bool) :=
  let p := (project isa).prepared
  (sites (b isa).files).filterMap fun a =>
    (Installation.atSite? p (Component.refl p.rules) (b isa) a).map (·.op.name)

private theorem provided : present false = expected ∧ present true = [] := by constructor <;> lem_rfl

-- No lists of special declarations are passed to these readers.
open Reconstruction.Whole in
private def check (isa : Bool) :=
  let p := (project isa).prepared
  let inc := Component.refl p.rules (D := p.types)
  let types := Bundle.ofInstall (NumTypes.reader p)
  let calls := Bundle.ofInstall (Installation.reader p inc)
  ((types.union calls).union (Bundle.ofInstall NumExtra.reader)).readerWith p inc 32 p.hooks

private theorem covered (isa : Bool) : ((check isa).files? (b isa).files rfl rfl).isSome := by
  cases isa <;> lem_rfl

private def use := lem_files% ["use.lem" => "import Num_extra let half x y = Num_extra.integerDiv_t x y"]

private theorem callable (isa : Bool) :
    (Standard.linkFiles (target isa) (files.append use).val).isOk = !isa := by
  cases isa <;> lem_rfl

private def later := lem_files% ["competing.lem" => "let integerDiv_t x y = x"]

private theorem competing :
    (sites (b true).files).filterMap (fun a =>
      let more := a.scope.remaining ++ later.val.flatMap (·.decls)
      (header? .isabelle a.install.extension {a.scope with remaining := more} a.decl a.pub).map (·.name.val)) =
      expected.erase "integerDiv_t" := by lem_rfl

private theorem rejects :
    (sites (b true).files).all fun a =>
      (header? .hol a.install.extension a.scope a.decl a.pub).isNone &&
      (header? .isabelle a.install.extension a.scope a.decl {a.pub with values := ["other"]}).isNone &&
      (header? .isabelle (a.install.extension.comp (.id _)) a.scope a.decl a.pub).isNone := by lem_rfl

private theorem separated : (b true).separated := by lem_rfl

private theorem locked (a : Site (b true).world) (ha : a ∈ sites (b true).files)
    (h : Header .isabelle a.install.extension a.scope a.decl a.pub)
    {z} (prior : Extension z (b true).world) :
    z.lookup (a.scope.key h.name.val) = none ∧ z.familyAt (a.scope.key h.name.val) = none :=
  h.absent (b true) (Site.job_mem ha) separated prior

run_elab do
  for name in [``reader, ``Header.isabelle, ``Header.recorded, ``Header.registered, ``Header.absent, ``valid,
      ``missing, ``provided, ``covered, ``callable, ``competing, ``rejects, ``locked] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra.Tests
