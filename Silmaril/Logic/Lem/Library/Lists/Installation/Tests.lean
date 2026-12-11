module

import all Silmaril.Logic.Lem.Library.Lists.Installation.Thms
import all Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Meaning.Read
import all Silmaril.Logic.Lem.Sugar.Source.Names
meta import Lean.Util.CollectAxioms

/-! # Import the polymorphic list constructor through its ASCII alias -/

namespace Silmaril.Logic.Lem.Library.Lists.Installation.Tests
open Core Elaboration CrossTarget.Scheduled Recursion.Spine
open scoped Shallow
set_option maxRecDepth 65536

-- The header and ASCII alias in rems-project/lem 3802cb04, library/list.lem:34–36.
-- See NOTICES/Lem/LICENSE.
private def files := lem_files% [
  "client.lem" => "import List
    val push : bool -> list bool -> list bool
    let push x xs = List.cons x xs
    assert seen : exists (b MEM push true []). b",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a

declare ascii_rep function (::) = `cons`"]

private def project (isa : Bool) := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

theorem whole (isa : Bool) : (Reconstruction.Whole.readLinked? (project isa)).isSome := by cases isa <;> lem_rfl

theorem observed (isa : Bool) : (project isa).development.claims.map Claim.run = [true] := by
  cases isa <;> lem_rfl

private abbrev b (isa : Bool) := (project isa).development
private def z (isa : Bool) := (sites (b isa).files).head (by cases isa <;> decide +kernel)

private theorem original (isa : Bool) :
    let a := z isa
    Binding a.install.extension a.scope a.decl a.pub :=
  let a := z isa
  ((check? a.install.extension a.scope a.pub a.decl).get (by cases isa <;> lem_rfl)).down

theorem admitted (isa : Bool) (I : Development.InstallPolicy) C (N : (Development.linked (b isa) I C).Model) :
    Agrees (z isa).through N.val :=
  linked _ (List.head_mem _) (original isa) I C N.property

theorem resolved (isa : Bool) :
    let w := (b isa).world
    ∃ c, w.lookup Cons.key = some ⟨Cons.scheme, c⟩ ∧ @Ordered.Constructor _ w.types c w.runtime :=
  designated (b isa) (List.head_mem _) (original isa) rfl

private def rejects (isa : Bool) :=
  let a := z isa
  let w := World.initial
  let ignoreHead : Elaboration.Body w.frag Cons.scheme := .lam (.lam (.var 0))
  (check? a.install.extension a.scope {} a.decl).isNone &&
    (check? a.install.extension {a.scope with path := ["Other"]} a.pub a.decl).isNone &&
    (check? (.id a.before) a.scope a.pub a.decl).isNone &&
    (check? (.add w Cons.key _ ignoreHead rfl) a.scope a.pub a.decl).isNone

theorem controls (isa : Bool) : rejects isa := by cases isa <;> lem_rfl

run_elab do
  for name in [``whole, ``observed, ``resolved, ``admitted, ``controls, ``Binding.bijective, ``target_iff, ``valid, ``reader] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Library.Lists.Installation.Tests
