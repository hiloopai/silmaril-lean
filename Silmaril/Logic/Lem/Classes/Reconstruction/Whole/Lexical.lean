module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Binding

/-! # Whole class bodies with the combined Standard expression rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole
open Core Elaboration Lem.Reconstruction.Expression

def Expressions.sum {w ns ps} (l r : Expressions w ns ps) : Expressions w ns ps :=
  ⟨l.forms.sum r.forms, Handler.sum l.code r.code, Condition.sum l.ready r.ready,
    Binding.Exposes.sum l.exposes r.exposes, Licensed.sum l.licensed r.licensed⟩

namespace Lexical

variable {t : Surface.Target} (p : Standard.Prepared t) {w v : World}
    (hr : w.rules = some p.rules) (hd : w.types = p.types) (ns : Namespace) (ps : List String)

theorem inline_exposes : Binding.Exposes (Read.Inline.Form w t ns ps) := by
  intro q n qs h; cases h <;> trivial

/-- All expression jobs and dictionary bodies use the same guarded
rules, instantiated in the world immediately before installation. -/
def profile : Profile p.rules p.types := fun w _ _ ns ps =>
  { forms := Read.Combined.Guarded.Form p w ns ps
    code := Read.Combined.Guarded.code p w ns ps
    ready := Read.Combined.Guarded.ready p w ns ps
    exposes := Read.Combined.Guarded.binding_exposes p w ns ps
    licensed := Read.Combined.Guarded.licensed p w ns ps }

def proposer (fuel : Nat) : Read.Proposer w (profile p w hr hd ns ps).code (profile p w hr hd ns ps).ready :=
  Read.Combined.Guarded.proposer p w ns ps hr hd fuel

def read? (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel := 256) :=
  readWith? p.classes f s d pub hr hd (profile p) (fun ps => (proposer p hr hd s.visible ps fuel).step) fuel

noncomputable def meaning (δ : TyEnv ps.length) :
    Handler (profile p w hr hd ns ps).forms (@Site.Value ps w.types δ) :=
  Read.Combined.Guarded.meaning p w ns ps δ

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (profile p w hr hd ns ps).code (profile p w hr hd ns ps).ready (meaning p hr hd ns ps δ) :=
  Read.Combined.Guarded.realizes p w ns ps δ

theorem denotes {f : Extension w v} {s d pub} {x : Header p.classes f s d pub}
    (b : Body (profile p) x) {c : v.frag.Const x.q.lower} (hc : v.lookup x.key = some ⟨x.q.lower, c⟩)
    (δ : TyEnv x.sig.params.length) (xs : @Env _ _ w.types δ (x.q.domains Ty.param)) :
    letI := w.types
    Curried.uncurry δ _ x.sig.result (v.runtimeAt f.types_eq _ c δ) xs =
      b.result.tree.denote w.runtime δ (meaning p x.on x.types s.visible x.sig.params δ) (Linked.namedValues x.q xs) :=
  b.denotes hc δ _ (realizes p x.on x.types s.visible x.sig.params δ) xs

end Lexical
end Silmaril.Logic.Lem.Classes.Reconstruction.Whole
