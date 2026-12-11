module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Binding.Thms

/-! # Whole class bodies with structured formals and preceding inline expansions -/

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

/-- Use the views, definitions, and method registrations of the
installation's preceding world, including in nested pattern lets. -/
def profile : Profile p.rules p.types := fun w hr hd ns ps =>
  let R := Pattern.Source.resolver p (.refl _) w hr hd ns ps
  let pat : Expressions w ns ps :=
    ⟨Pattern.Source.Form R, Pattern.Source.code (w.listsIncludes hr rfl), Pattern.Source.strict,
      Pattern.Source.binding_exposes R, Pattern.Source.standard_licensed p (.refl _) w hr hd ns ps⟩
  let inl : Expressions w ns ps :=
    ⟨Read.Inline.Form w t ns ps, Read.Inline.code, Read.Inline.ready, inline_exposes ns ps,
      Read.Inline.licensed (Read.Combined.includesInline p) hr⟩
  (classes p.classes w hr hd ns ps).sum (inl.sum pat)

def proposer (fuel : Nat) : Read.Proposer w (profile p w hr hd ns ps).code (profile p w hr hd ns ps).ready :=
  let go := synthUsing w (p.hooks.runGroup w hr hd) ns ps fuel
  let pat := Pattern.Source.standard p (.refl _) w hr hd ns ps p.hooks fuel
  (propose p.classes hr hd ns ps fuel).sum ((Read.Inline.proposer t go).sum pat)

def read? (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel := 256) :=
  readWith? p.classes f s d pub hr hd (profile p) (fun ps => (proposer p hr hd s.visible ps fuel).step) fuel

noncomputable def meaning (δ : TyEnv ps.length) :
    Handler (profile p w hr hd ns ps).forms (@Site.Value ps w.types δ) :=
  letI := w.types
  Handler.sum (Whole.meaning p.classes hr hd ns w.runtime δ)
    (Handler.sum (Read.Inline.meaning w.runtime δ)
      (Pattern.Source.meaning (R := Pattern.Source.resolver p (.refl _) w hr hd ns ps) δ))

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (profile p w hr hd ns ps).code (profile p w hr hd ns ps).ready (meaning p hr hd ns ps δ) :=
  letI := w.types
  Realizes.sum (Whole.realizes p.classes hr hd ns w.runtime δ (w.dataLaw (by simp [hr])))
    (Realizes.sum (Read.Inline.realizesAt rfl δ)
      (Pattern.Source.realizes (R := Pattern.Source.resolver p (.refl _) w hr hd ns ps) (w.listsIncludes hr rfl) δ))

theorem denotes {f : Extension w v} {s d pub} {x : Header p.classes f s d pub}
    (b : Body (profile p) x) {c : v.frag.Const x.q.lower} (hc : v.lookup x.key = some ⟨x.q.lower, c⟩)
    (δ : TyEnv x.sig.params.length) (xs : @Env _ _ w.types δ (x.q.domains Ty.param)) :
    letI := w.types
    Curried.uncurry δ _ x.sig.result (v.runtimeAt f.types_eq _ c δ) xs =
      b.result.tree.denote w.runtime δ (meaning p x.on x.types s.visible x.sig.params δ) (Linked.namedValues x.q xs) :=
  b.denotes hc δ _ (realizes p x.on x.types s.visible x.sig.params δ) xs

end Lexical
end Silmaril.Logic.Lem.Classes.Reconstruction.Whole
