module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Focus
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Call
public import Silmaril.Logic.Lem.Pattern.Source.Completion.Whole

/-! # Optional query readings in a signed declaration's original scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
open Core Elaboration Reconstruction Reconstruction.Expression Reconstruction.Expression.Read
open Pattern.Source.Completion

variable {t : Surface.Target} (p : Lem.Standard.Prepared t) {r : Rules}
    (inc : Component p.rules r p.types) (jobs : List Job) (file : String)
    (w : World) (ns : Namespace) (ps : List String)

abbrev forms : Forms ps :=
  (Scoped.forms p inc w ns ps file).sum (Form p inc jobs file w ns ps)

def emit : Handler (forms p inc jobs file w ns ps) (Site.Code w.frag) :=
  Handler.sum (Scoped.code p inc w ns ps file) code

def meets : Condition (forms p inc jobs file w ns ps) w.frag :=
  Condition.sum (Scoped.ready p inc w ns ps file) ready

variable (hr : w.rules = some r) (hd : w.types = p.types)

/-- Try only the original indexed head and the original marked inline
application. Re-elaboration suggests operands, never an interpretation. -/
def proposer (hooks : Hooks (some r) p.types) (header : Header jobs file ns ps) (fuel := 256) :
    Proposer w (emit p inc jobs file w ns ps) (meets p inc jobs file w ns ps)
  | ⟨ls, Γ, .app f x, b⟩, u => do
    let q : Site ps := ⟨ls, Γ, .app f x, b⟩
    let some v := focus? w header q fuel | none
    let ctx := context p inc w ns hr
    if let some a := Classes.Reconstruction.Indexed.candidate? (ps := ps) (ls := ls) w ctx ns fuel v.keys f x u then
      return ⟨_, _, .inr (.call hr header v a.call a.seen), a.children, a.emits, trivial⟩
    let go : Elaboration.Recur w ns ps := fun xs Δ e hint =>
      synthGroup w (clauseHookKeys fuel w (hooks.runGroup w hr hd)) ns ps fuel xs Δ
        (v.keys.forward (ls := ls) xs Δ) e hint none
    let a ← Inline.application? t go f x u
    let tag : Combined.Guarded.Form p w ns ps q a.sites :=
      ⟨r, inc, hr, hd, .inr (.inl (.inl a.tag))⟩
    return ⟨a.count, a.sites, .inl (.inl tag), a.children, a.emits, a.ready⟩
  | _, _ => none

abbrev profile (C : Whole.Contract) : Whole.Profile := ⟨forms p inc jobs file, C⟩

abbrev alignment {C : Whole.Contract} (L : Whole.Contract.Law C) : Whole.Alignment (profile p inc jobs file C) :=
  ⟨emit p inc jobs file, meets p inc jobs file, L⟩

/-- Keep ordinary and already permitted readings first. Retry a failed
closed definition only when its complete node and signature match one
original signed job. Installations and completion grants are unchanged. -/
def reader {C : Whole.Contract} {L : Whole.Contract.Law C}
    (install : Whole.InstallReaderAt L (some r) p.types) (hooks : Hooks (some r) p.types)
    (allow : Permit p.patterns r) (miss : Option (Point p r)) (fuel := 256) :
    Whole.ReaderAt (alignment p inc jobs file L) (some r) p.types where
  expression w hr hd ns ps :=
    let base := Combined.Guarded.proposerWith p w ns ps inc hr hd fuel hooks
    let opt := Extra.proposer p inc w hr hd ns ps file hooks allow miss fuel
    let ordinary : Proposer w (emit p inc jobs file w ns ps) (meets p inc jobs file w ns ps) :=
      fun q u => ((base.sum opt) q u).map Proposal.left
    fun ls Γ e {a} u => Read.read w ns _ _ ordinary.step fuel ls Γ e u <|> do
      if !ls.isEmpty then none else
      let some h := header? jobs file ns ps e a | none
      let ext := proposer p inc jobs file w ns ps hr hd hooks h.val fuel
      let both : Read.Step w ns _ _ := fun go xs Δ v {_} t =>
        ordinary.step go xs Δ v t <|> ext.step go xs Δ v t
      Read.read w ns _ _ both fuel ls Γ e u
  install := install

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
