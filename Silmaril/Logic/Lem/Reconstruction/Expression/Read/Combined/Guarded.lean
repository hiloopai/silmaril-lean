module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union

/-! # Reading the expression jobs of a whole Lem link in their lexical worlds -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
open Core Elaboration
variable {t : Surface.Target} (p : Standard.Prepared t) (w : World) (ns : Namespace) (ps : List String)

/-- The profile is indexed by an arbitrary world. A tag can only use
installed forms in a world with the prepared policy and carriers. -/
structure Form (q : Site ps) {n : Nat} (qs : Fin n → Site ps) where
  rules_eq : w.rules = some p.rules
  types_eq : w.types = p.types
  tag : At.forms p ⟨w, rules_eq, types_eq⟩ ps ns q qs

def code : Handler (Form p w ns ps) (Site.Code w.frag) :=
  fun op => At.code p ⟨w, op.rules_eq, op.types_eq⟩ ps ns op.tag

def ready : Condition (Form p w ns ps) w.frag :=
  fun op => At.ready p ⟨w, op.rules_eq, op.types_eq⟩ ps ns op.tag

theorem licensed : Licensed w ns (code p w ns ps) (ready p w ns ps) :=
  fun op => At.licensed p ⟨w, op.rules_eq, op.types_eq⟩ ns op.tag

noncomputable def meaning (δ : TyEnv ps.length) : Handler (Form p w ns ps) (@Site.Value ps w.types δ) :=
  fun op => Mixed.onTypes op.types_eq.symm (At.meaning p ⟨w, op.rules_eq, op.types_eq⟩ ns δ) op.tag

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code p w ns ps) (ready p w ns ps) (meaning p w ns ps δ) :=
  fun op => Mixed.realizes_onTypes op.types_eq rfl
    (At.realizes p ⟨w, op.rules_eq, op.types_eq⟩ ns δ) op.tag

/-- Wrap only the proposed tag. Ordinary syntax, operand contexts and
the comparison with the supplied Core term are unchanged. -/
def proposer (hr : w.rules = some p.rules) (hd : w.types = p.types) (fuel : Nat) :
    Proposer w (code p w ns ps) (ready p w ns ps) :=
  let next := At.proposer p ⟨w, hr, hd⟩ ps ns fuel
  fun q u => (next q u).map fun a =>
    ⟨a.count, a.sites, ⟨hr, hd, a.tag⟩, a.children, a.emits, a.ready⟩

abbrev profile (C : Whole.Contract) : Whole.Profile := ⟨Form p, C⟩

abbrev alignment {C : Whole.Contract} (L : Whole.Contract.Law C) : Whole.Alignment (profile p C) :=
  ⟨code p, ready p, L⟩

def reader {C : Whole.Contract} {L : Whole.Contract.Law C}
    (install : Whole.InstallReaderAt L (some p.rules) p.types) (fuel := 256) :
    Whole.ReaderAt (alignment p L) (some p.rules) p.types where
  expression w hr hd ns ps := read _ _ _ _ (proposer p w ns ps hr hd fuel).step fuel
  install := install

/-- With no installation contracts, any installation stops coverage. -/
def expressions (fuel := 256) : Whole.ReaderAt (alignment p Whole.Alignment.ordinary.install) (some p.rules) p.types :=
  reader p (fun _ _ _ => none) fuel

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
