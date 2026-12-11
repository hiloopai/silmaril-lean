module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union

/-! # Reading the expression jobs of a whole Lem link in their lexical worlds -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
open Core Elaboration
variable {t : Surface.Target} (p : Standard.Prepared t) (w : World) (ns : Namespace) (ps : List String)

/-- The profile is indexed by an arbitrary world. A tag can only use
installed forms in the actual policy, with the prepared carriers. -/
structure Form (q : Site ps) {n : Nat} (qs : Fin n → Site ps) where
  ofComponent ::
  policy : Rules
  part : Component p.rules policy p.types
  rules_eq : w.rules = some policy
  types_eq : w.types = p.types
  tag : Under.forms p part ⟨w, rules_eq, types_eq⟩ ps ns q qs

/-- Specialization for an unextended Standard link. -/
def Form.mk {p : Standard.Prepared t} {w : World} {ns : Namespace} {ps : List String}
    {q : Site ps} {n} {qs : Fin n → Site ps}
    (rules_eq : w.rules = some p.rules) (types_eq : w.types = p.types)
    (tag : At.forms p ⟨w, rules_eq, types_eq⟩ ps ns q qs) : Form p w ns ps q qs :=
  ⟨p.rules, .refl _, rules_eq, types_eq, tag⟩

def code : Handler (Form p w ns ps) (Site.Code w.frag) :=
  fun op => Under.code p op.part ⟨w, op.rules_eq, op.types_eq⟩ ps ns op.tag

def ready : Condition (Form p w ns ps) w.frag :=
  fun op => Under.ready p op.part ⟨w, op.rules_eq, op.types_eq⟩ ps ns op.tag

theorem licensed : Licensed w ns (code p w ns ps) (ready p w ns ps) :=
  fun op => Under.licensed p op.part ⟨w, op.rules_eq, op.types_eq⟩ ns op.tag

noncomputable def meaning (δ : TyEnv ps.length) : Handler (Form p w ns ps) (@Site.Value ps w.types δ) :=
  fun op => Mixed.onTypes op.types_eq.symm (Under.meaning p op.part ⟨w, op.rules_eq, op.types_eq⟩ ns δ) op.tag

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code p w ns ps) (ready p w ns ps) (meaning p w ns ps δ) :=
  fun op => Mixed.realizes_onTypes op.types_eq rfl
    (Under.realizes p op.part ⟨w, op.rules_eq, op.types_eq⟩ ns δ) op.tag

/-- Wrap only the proposed tag. Ordinary syntax, operand contexts and
the comparison with the supplied Core term are unchanged. -/
def proposerWith {r : Rules} (inc : Component p.rules r p.types)
    (hr : w.rules = some r) (hd : w.types = p.types) (fuel : Nat)
    (hooks : Hooks (some r) p.types := p.adapter r inc) :
    Proposer w (code p w ns ps) (ready p w ns ps) :=
  let next := Under.proposer p inc ⟨w, hr, hd⟩ ps ns fuel hooks
  fun q u => (next q u).map fun a =>
    ⟨a.count, a.sites, ⟨r, inc, hr, hd, a.tag⟩, a.children, a.emits, a.ready⟩

def proposer (hr : w.rules = some p.rules) (hd : w.types = p.types) (fuel : Nat) :
    Proposer w (code p w ns ps) (ready p w ns ps) :=
  proposerWith p w ns ps (.refl _) hr hd fuel

abbrev profile (C : Whole.Contract) : Whole.Profile := ⟨Form p, C⟩

abbrev alignment {C : Whole.Contract} (L : Whole.Contract.Law C) : Whole.Alignment (profile p C) :=
  ⟨code p, ready p, L⟩

/-- The component identifies Standard's imports. Optional hooks
suggest operands. Each installer must check the issued job itself. -/
def readerWith {r : Rules} (inc : Component p.rules r p.types) {C : Whole.Contract} {L : Whole.Contract.Law C}
    (install : Whole.InstallReaderAt L (some r) p.types) (fuel := 256)
    (hooks : Hooks (some r) p.types := p.adapter r inc) :
    Whole.ReaderAt (alignment p L) (some r) p.types where
  expression w hr hd ns ps := read _ _ _ _ (proposerWith p w ns ps inc hr hd fuel hooks).step fuel
  install := install

def expressionsWith {r : Rules} (inc : Component p.rules r p.types) (fuel := 256)
    (hooks : Hooks (some r) p.types := p.adapter r inc) :
    Whole.ReaderAt (alignment p Whole.Alignment.ordinary.install) (some r) p.types :=
  readerWith p inc (fun _ _ _ => none) fuel hooks

def reader {C : Whole.Contract} {L : Whole.Contract.Law C}
    (install : Whole.InstallReaderAt L (some p.rules) p.types) (fuel := 256) :
    Whole.ReaderAt (alignment p L) (some p.rules) p.types :=
  readerWith p (.refl _) install fuel

/-- With no installation contracts, any installation stops coverage. -/
def expressions (fuel := 256) : Whole.ReaderAt (alignment p Whole.Alignment.ordinary.install) (some p.rules) p.types :=
  reader p (fun _ _ _ => none) fuel

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
