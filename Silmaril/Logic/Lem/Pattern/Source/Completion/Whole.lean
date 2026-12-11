module

public import Silmaril.Logic.Lem.Pattern.Source.Completion.Read
public import Silmaril.Logic.Lem.Pattern.Source.Standard
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
public import Silmaril.Logic.Lem.Sugar.Standard.Defs

/-! # Reading completed patterns in a larger policy over Standard carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Completion
open Core Elaboration Reconstruction Reconstruction.Expression
open Reconstruction.Expression.Read (Proposer)
open Reconstruction.Expression.Read.Combined
variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)

/-- An interpretation of the do miss symbol in the actual policy basis. -/
abbrev Point (r : Rules) := @Includes p.types _ _ (r.basis p.types).reference
  (Sugar.Standard.completion p HOL.Pointed.point)

def pointBasis := Basis.onWith (Sugar.Standard.completion p HOL.Pointed.point)
  (Single.symbolEq Sugar.arbitraryScheme)

theorem pointBasis_reference (D : TypeModel) :
    (pointBasis p D).reference = (Basis.on (Sugar.Standard.completion p HOL.Pointed.point) D).reference := rfl

def rightPoint (r : Rules) : Point p (Sugar.Standard.extendBasis (pointBasis p) r) :=
  includeThrough (Basis.right (r.basis p.types) (pointBasis p p.types))
    (Basis.onSelf (Sugar.Standard.completion p HOL.Pointed.point))

variable (w : World) (hr : w.rules = some r) (hd : w.types = p.types)
    (ns : Namespace) (ps : List String)

def symbol (choice : Point p r) : w.frag.Const Sugar.arbitraryScheme :=
  letI := p.types
  (includeThrough (w.includes hr hd) choice).hom _ .fresh

theorem symbol_value (choice : Point p r) (δ : TyEnv 1) :
    w.runtimeAt hd Sugar.arbitraryScheme (symbol p w hr hd choice) δ = (δ 0).point :=
  letI := p.types
  congrFun (congrFun (congrFun (includeThrough (w.includes hr hd) choice).agrees _) .fresh) δ

abbrev doKit (choice : Point p r) :=
  Sugar.Source.Meaning.kit p inc w hr hd none (some (symbol p w hr hd choice))

/-- Scope the extra rules to the named source. The parser retains
the locations on the scrutinee, the first row and the body. -/
def file? : Surface.ExprNode → Option String
  | .cases (some e) _ | .lambda _ e | .doBlock _ _ e => some e.span.start.file
  | .cases none ((_, e) :: _) => some e.span.start.file
  | _ => none

inductive Extra (root : String) : Forms ps where
  | pat {q n} {qs : Fin n → Site ps} (hr : w.rules = some r) (hd : w.types = p.types)
      (localFile : file? q.node = some root)
      (tag : Form (resolver p inc w hr hd ns ps) q qs) : Extra root q qs
  | action {q n} {qs : Fin n → Site ps} (hr : w.rules = some r) (hd : w.types = p.types)
      (localFile : file? q.node = some root) (choice : Point p r)
      (tag : Sugar.Source.Meaning.forms (O := (doKit p inc w hr hd choice).observations)
        (p.sugar.config w.frame ns ps (doKit p inc w hr hd choice)) q qs) : Extra root q qs

variable (root : String)
namespace Extra

def code : Handler (Extra p inc w ns ps root) (Site.Code w.frag)
  | _, _, _, .pat h _ _ tag => Source.code (w.listsIncludes h rfl) tag
  | _, _, _, .action h d _ x tag =>
    let k := doKit p inc w h d x
    Sugar.Source.Meaning.code (O := k.observations) (p.sugar.config w.frame ns ps k) tag

def ready : Condition (Extra p inc w ns ps root) w.frag
  | _, _, _, .pat _ _ _ tag => Completion.ready p.patterns r tag
  | _, _, _, .action h d _ x tag =>
    let k := doKit p inc w h d x
    Sugar.Source.Meaning.ready (O := k.observations) (p.sugar.config w.frame ns ps k) tag

noncomputable def meaning (δ : TyEnv ps.length) : Handler (Extra p inc w ns ps root) (@Site.Value ps w.types δ)
  | _, _, _, .pat _ _ _ tag => Source.meaning δ tag
  | _, _, _, .action h d _ x tag =>
    let k := doKit p inc w h d x
    Sugar.Source.Meaning.value (O := k.observations) (p.sugar.config w.frame ns ps k) δ tag

theorem licensed : Licensed w ns (code p inc w ns ps root) (ready p inc w ns ps root)
  | _, _, _, .pat h d _ tag =>
    Completion.licensed h (p.patternImports inc w h d).1 (p.patternImports inc w h d).2 (w.listsIncludes h rfl) tag
  | _, _, _, .action h d _ x tag => Sugar.Source.Meaning.standard_licensed p inc w h ns ps (doKit p inc w h d x) tag

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code p inc w ns ps root) (ready p inc w ns ps root) (meaning p inc w ns ps root δ)
  | _, _, _, .pat h d _ tag =>
    Completion.realizes (r := r) (p.patternImports inc w h d).1 (p.patternImports inc w h d).2 (w.listsIncludes h rfl) δ tag
  | _, _, _, .action h d _ x tag =>
    let k := doKit p inc w h d x
    let c := p.sugar.config w.frame ns ps k
    Sugar.Source.Meaning.realizes (O := k.observations) c δ (Sugar.Source.Meaning.ready (O := k.observations) c) tag

def proposer (hooks : Hooks (some r) p.types) (allow : Permit p.patterns r)
    (miss : Option (Point p r)) (fuel : Nat) : Proposer w (code p inc w ns ps root) (ready p inc w ns ps root) :=
  fun q u =>
  if loc : file? q.node = some root then
    if q.node matches .doBlock .. then
      match miss with
      | none => none
      | some x =>
        let offer := Sugar.Source.Meaning.standard p inc w hr hd ns ps none (some (symbol p w hr hd x))
        (offer q u).map fun a => ⟨a.count, a.sites, .action hr hd loc x a.tag, a.children, a.emits, a.ready⟩
    else
      let go := synthUsing w (hooks.runGroup w hr hd) ns ps fuel
      let i := Read.Mixed.standardWith p inc ⟨w, hr, hd⟩
      let offer := Completion.propose (resolver p inc w hr hd ns ps) (w.listsIncludes hr rfl)
        (Read.Mixed.patternInput i ps ns go q) allow
      (offer q u).map fun a => ⟨a.count, a.sites, .pat hr hd loc a.tag, a.children, a.emits, a.ready⟩
  else none

theorem outside (hooks : Hooks (some r) p.types) (allow : Permit p.patterns r)
    (miss : Option (Point p r)) (fuel : Nat) (q : Site ps) (u : q.Code w.frag)
    (away : file? q.node ≠ some root) :
    proposer p inc w hr hd ns ps root hooks allow miss fuel q u = none := by
  simp only [proposer, dite_eq_right away]

end Extra

namespace Scoped

abbrev forms : Forms ps := Forms.sum (Guarded.Form p w ns ps) (Extra p inc w ns ps root)
def code : Handler (forms p inc w ns ps root) (Site.Code w.frag) :=
  Handler.sum (Guarded.code p w ns ps) (Extra.code p inc w ns ps root)
def ready : Condition (forms p inc w ns ps root) w.frag :=
  Condition.sum (Guarded.ready p w ns ps) (Extra.ready p inc w ns ps root)
noncomputable def meaning (δ : TyEnv ps.length) : Handler (forms p inc w ns ps root) (@Site.Value ps w.types δ) :=
  Handler.sum (Guarded.meaning p w ns ps δ) (Extra.meaning p inc w ns ps root δ)

theorem licensed : Licensed w ns (code p inc w ns ps root) (ready p inc w ns ps root) :=
  Licensed.sum (Guarded.licensed p w ns ps) (Extra.licensed p inc w ns ps root)

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code p inc w ns ps root) (ready p inc w ns ps root) (meaning p inc w ns ps root δ) :=
  letI := w.types
  Realizes.sum (Guarded.realizes p w ns ps δ) (Extra.realizes p inc w ns ps root δ)

abbrev profile (C : Whole.Contract) : Whole.Profile := ⟨fun w ns ps => forms p inc w ns ps root, C⟩

abbrev alignment {C : Whole.Contract} (L : Whole.Contract.Law C) : Whole.Alignment (profile p inc root C) :=
  ⟨fun w ns ps => code p inc w ns ps root, fun w ns ps => ready p inc w ns ps root, L⟩

/-- Try the ordinary reader first. Optional forms visit their original
children recursively and never change the installation contract. -/
def reader {C : Whole.Contract} {L : Whole.Contract.Law C}
    (install : Whole.InstallReaderAt L (some r) p.types) (hooks : Hooks (some r) p.types)
    (allow : Permit p.patterns r) (miss : Option (Point p r)) (fuel := 256) :
    Whole.ReaderAt (alignment p inc root L) (some r) p.types where
  expression w hr hd ns ps :=
    let base := Guarded.proposerWith p w ns ps inc hr hd fuel hooks
    let opt := Extra.proposer p inc w hr hd ns ps root hooks allow miss fuel
    Read.read _ _ _ _ (base.sum opt).step fuel
  install := install

end Scoped
end Silmaril.Logic.Lem.Pattern.Source.Completion
