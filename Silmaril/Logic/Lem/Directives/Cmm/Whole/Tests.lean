module

import Silmaril.Logic.Lem.Directives.Cmm.Whole.Read
import Silmaril.Logic.Lem.Directives.Cmm.Whole.Thms
import all Silmaril.Logic.Lem.Directives.Cmm.Examples
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
meta import Lean.Util.CollectAxioms

/-! # Reading the two original Cmm definitions and refusing changed transitions -/

namespace Silmaril.Logic.Lem.Directives.Cmm.Whole.Tests
open Core Elaboration Shallow Reconstruction
set_option maxRecDepth 65536

example (p : Standard.Prepared .hol) {r} (inc : Component p.rules r p.types)
    (B : Whole.Bundle (some r) p.types) : Whole.Bundle (some r) p.types :=
  (Whole.Bundle.ofInstall (reader p inc)).union B

noncomputable section

private def p := Examples.prep
private def link : DevelopmentWith (Cmm.rules.union p.rules rfl) p.types Examples.src.val := Examples.hol
private def inc := Component.right (a := Cmm.rules) (b := p.rules) (D := p.types) rfl
private abbrev Cut := CrossTarget.Scheduled.Site link.world
private def cuts := (CrossTarget.Scheduled.sites link.files).filter (·.decl.val matches .directive ..)
private theorem two : cuts.length = 2 := by lem_rfl

attribute [local irreducible] p link

private theorem hr {r D fs} (b : DevelopmentWith r D fs) (a : CrossTarget.Scheduled.Site b.world) :
    a.before.rules = some r := a.through.rules_eq.symm.trans b.files.extension.rules_eq

private theorem hd {r D fs} (b : DevelopmentWith r D fs) (a : CrossTarget.Scheduled.Site b.world) :
    a.before.types = D := a.through.types_eq.symm.trans b.files.extension.types_eq

private def probe (a : Cut) {v} (f : Extension a.before v) (d : Surface.Decl) (pub : Publication) :=
  (entry? p inc (hr link a) (hd link a) a.scope pub d f).isSome

private theorem valid : cuts.all fun a => probe a a.install.extension a.decl a.pub := by decide +kernel

private theorem accepted (a : Cut) (ha : a ∈ cuts) :
    (reader p inc (hr link a) (hd link a) a.install).isSome := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, here, _⟩ :=
    link.install_site (CrossTarget.Scheduled.Site.job_mem (List.mem_filter.mp ha).1)
  exact (reader_iff ..).mpr ⟨List.all_eq_true.mp valid a ha, by rw [here]; rfl⟩

private theorem installed (a : Cut) (ha : a ∈ cuts) :
    ∃ x : Whole.Installation (contract p inc) a.install.extension a.scope a.decl a.pub, law p inc x :=
  ((reader p inc (hr link a) (hd link a) a.install).get (accepted a ha)).down

/-- Same declaration, key, signature and preceding world. Substituting
the other target's definition must fail the syntax comparison. -/
private def refuses (a : Cut) : Bool := Id.run do
  let some o := Cmm.candidate a.scope a.decl.val | return false
  if h : a.before.lookup o.key = none then
    let f := Extension.add a.before o.key o.scheme (fallback _ o) h
    return !probe a f a.decl a.pub && !probe a (.id _) a.decl a.pub &&
      !probe a a.install.extension a.decl {}
  else return false

private theorem controls : cuts.all refuses := by decide +kernel

end

run_elab do
  for n in [``printerAllocations, ``printerDescription,
      ``reader, ``reader_iff, ``qualified_lower, ``bijective, ``defined_denotes, ``linked, ``set_iff,
      ``prefixes_iff, ``order_missing, ``two, ``installed, ``controls] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Directives.Cmm.Whole.Tests
