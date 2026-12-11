module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded

/-! # A grouped application at a traced query operand -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
open Core Elaboration Reconstruction.Expression

variable {t : Surface.Target} (p : Lem.Standard.Prepared t) {r : Rules}
    (inc : Component p.rules r p.types) (jobs : List Job) (file : String)
    (w : World) (ns : Namespace) (ps : List String)

abbrev context (hr : w.rules = some r) :=
  (Classes.Adapter.inventory ((p.classes.trans inc).readNotes hr) ns).context

/-- Reuse the indexed class application and its ordered evidence. The
difference from the isolated reader is the source of the local keys. -/
inductive Form : Forms ps where
  | call {ls Γ f x b} (hr : w.rules = some r) (h : Header jobs file ns ps)
      (u : Focus w h ⟨ls, Γ, .app f x, b⟩)
      (c : Classes.Reconstruction.Indexed.Call w (context p inc w ns hr) ns ps ls Γ f x b)
      (seen : Classes.Adapter.Domains (Classes.Adapter.Inputs w (context p inc w ns hr) ns ps ls Γ)
        u.keys (c.ref.scheme.body.subst c.ref.args) c.args c.domains b) :
      Form ⟨ls, Γ, .app f x, b⟩ (c.operands.sites ls Γ)

variable {p inc jobs file w ns ps}

def code : Handler (Form p inc jobs file w ns ps) (Site.Code w.frag)
  | _, _, _, .call _ _ _ c _ => Classes.Reconstruction.Indexed.code (.call c)

def ready : Condition (Form p inc jobs file w ns ps) w.frag := fun _ _ => True

def meaning {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length) :
    Handler (Form p inc jobs file w ns ps) (Site.Value δ)
  | _, _, _, .call _ _ _ c _ => Classes.Reconstruction.Indexed.meaning M δ (.call c)

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
