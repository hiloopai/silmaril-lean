module

public import Silmaril.Logic.Lem.Pattern.Source.Completion.Whole

/-! # Optional pattern rules at the issuing files of a linked history -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Completion.Listed
open Core Elaboration Reconstruction Reconstruction.Expression
open Reconstruction.Expression.Read (Proposer)
open Reconstruction.Expression.Read.Combined

/-- The source node retains the spans of the original operands and
patterns. Check both endpoints, including in arms after the first. -/
def spans : Surface.ExprNode → List Surface.Span
  | .cases src rows => src.toList.map (·.span) ++ rows.flatMap fun (p,e) => [p.span,e.span]
  | .lambda ps e => e.span :: ps.map (·.span)
  | .doBlock path rows e => path.root.span :: e.span :: path.rest.map (·.span) ++
      rows.flatMap fun (p,x) => [p.span,x.span]
  | _ => []

abbrev Located (e : Surface.ExprNode) (file : String) : Prop :=
  ∀ s ∈ spans e, s.start.file = file ∧ s.stop.file = file

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
  (w : World) (hr : w.rules = some r) (hd : w.types = p.types) (ns : Namespace) (ps : List String)
  (files : List String)

/-- Keep the exact issuing name and the original file-specific rule
in each tree, independently of the root through which it was imported. -/
structure Tag (q : Site ps) {n : Nat} (qs : Fin n → Site ps) where
  file : String
  member : file ∈ files
  located : Located q.node file
  extra : Extra p inc w ns ps file q qs

namespace Tag
variable {p inc w ns ps files} {q : Site ps} {n : Nat} {qs : Fin n → Site ps}
  (x : Tag p inc w ns ps files q qs)

theorem issuing : file? q.node = some x.file := by
  cases x.extra <;> assumption

theorem permitted (x : Tag p inc w ns ps files q qs) {file : String}
    (atFile : file? q.node = some file) : file ∈ files ∧ Located q.node file :=
  (Option.some.inj (x.issuing.symm.trans atFile)) ▸ ⟨x.member,x.located⟩

end Tag

def extraCode : Handler (Tag p inc w ns ps files) (Site.Code w.frag) :=
  fun x => Extra.code p inc w ns ps x.file x.extra
def extraReady : Condition (Tag p inc w ns ps files) w.frag :=
  fun x => Extra.ready p inc w ns ps x.file x.extra
noncomputable def extraMeaning (δ : TyEnv ps.length) :
    Handler (Tag p inc w ns ps files) (@Site.Value ps w.types δ) :=
  fun x => Extra.meaning p inc w ns ps x.file δ x.extra

abbrev forms : Forms ps := Forms.sum (Guarded.Form p w ns ps) (Tag p inc w ns ps files)
def code : Handler (forms p inc w ns ps files) (Site.Code w.frag) :=
  Handler.sum (Guarded.code p w ns ps) (extraCode p inc w ns ps files)
def ready : Condition (forms p inc w ns ps files) w.frag :=
  Condition.sum (Guarded.ready p w ns ps) (extraReady p inc w ns ps files)
noncomputable def meaning (δ : TyEnv ps.length) : Handler (forms p inc w ns ps files) (@Site.Value ps w.types δ) :=
  Handler.sum (Guarded.meaning p w ns ps δ) (extraMeaning p inc w ns ps files δ)

theorem licensed : Licensed w ns (code p inc w ns ps files) (ready p inc w ns ps files) :=
  Licensed.sum (Guarded.licensed p w ns ps)
    (fun {q n qs} (x : Tag p inc w ns ps files q (n := n) qs) => Extra.licensed p inc w ns ps x.file x.extra)

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code p inc w ns ps files) (ready p inc w ns ps files) (meaning p inc w ns ps files δ) :=
  letI := w.types
  Realizes.sum (Guarded.realizes p w ns ps δ)
    (fun {q n qs} (x : Tag p inc w ns ps files q (n := n) qs) => Extra.realizes p inc w ns ps x.file δ x.extra)

/-- Dispatch once by the retained location. No search through other
files' worlds, symbol tables or prior successful readings. -/
def proposer (hooks : Hooks (some r) p.types) (allow : Permit p.patterns r)
    (miss : Option (Point p r)) (fuel : Nat) :
    Proposer w (extraCode p inc w ns ps files) (extraReady p inc w ns ps files) := fun q u => do
  let some file := file? q.node | none
  if h : file ∈ files ∧ Located q.node file then
    let offer := Extra.proposer p inc w hr hd ns ps file hooks allow miss fuel
    (offer q u).map fun v => ⟨v.count,v.sites,⟨file,h.1,h.2,v.tag⟩,v.children,v.emits,v.ready⟩
  else none

abbrev profile (C : Whole.Contract) : Whole.Profile := ⟨fun w ns ps => forms p inc w ns ps files, C⟩
abbrev alignment {C : Whole.Contract} (L : Whole.Contract.Law C) : Whole.Alignment (profile p inc files C) :=
  ⟨fun w ns ps => code p inc w ns ps files, fun w ns ps => ready p inc w ns ps files, L⟩

/-- One alignment and one installation law for the entire history.
Unlisted files can still use the ordinary guarded reader. -/
def reader {C : Whole.Contract} {L : Whole.Contract.Law C}
    (install : Whole.InstallReaderAt L (some r) p.types) (hooks : Hooks (some r) p.types)
    (allow : Permit p.patterns r) (miss : Option (Point p r)) (fuel := 256) :
    Whole.ReaderAt (alignment p inc files L) (some r) p.types where
  expression w hr hd ns ps :=
    let base := Guarded.proposerWith p w ns ps inc hr hd fuel hooks
    let opt := proposer p inc w hr hd ns ps files hooks allow miss fuel
    Read.read _ _ _ _ (base.sum opt).step fuel
  install := install

end Silmaril.Logic.Lem.Pattern.Source.Completion.Listed
