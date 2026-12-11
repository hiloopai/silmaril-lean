module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Install

/-! # Qualified value operands under the active Standard component -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Under
open Core Elaboration Lem.Reconstruction.Expression
open Lem.Reconstruction.Whole (InstallReaderAt)

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)

/-- The header and all extended expression tags use this particular
component's preceding history, including its selected instances. -/
def profile : Profile r p.types := fun w hr hd ns ps =>
  let a : Read.Mixed.WorldAt r p.types := ⟨w, hr, hd⟩
  { forms := Read.Combined.Under.forms p inc a ps ns
    code := Read.Combined.Under.code p inc a ps ns
    ready := Read.Combined.Under.ready p inc a ps ns
    exposes := Read.Combined.Under.binding_exposes p inc a ps ns
    licensed := Read.Combined.Under.licensed p inc a ns }

variable {w v : World} (hr : w.rules = some r) (hd : w.types = p.types)

/-- The hooks can propose missing children. The reader checks each
child against the actual body added to the preceding world. -/
def read? (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel := 256)
    (hooks : Hooks (some r) p.types := p.adapter r inc) :=
  readWith? (p.classes.trans inc) f s d pub hr hd (profile p inc)
    (fun ps => (Read.Combined.Under.proposer p inc ⟨w, hr, hd⟩ ps s.visible fuel hooks).step) fuel

def install (fuel := 256) (hooks : Hooks (some r) p.types := p.adapter r inc) :
    InstallReaderAt (lawWith (p.classes.trans inc) (profile p inc)) (some r) p.types :=
  installWith (p.classes.trans inc) (profile p inc)
    (fun w on eq ns ps => (Read.Combined.Under.proposer p inc ⟨w, on, eq⟩ ps ns fuel hooks).step) fuel

noncomputable def meaning (ns : Namespace) (ps : List String) (δ : TyEnv ps.length) :
    Handler (profile p inc w hr hd ns ps).forms (@Site.Value ps w.types δ) :=
  Read.Mixed.onTypes hd.symm (Read.Combined.Under.meaning p inc ⟨w, hr, hd⟩ ns δ)

theorem realizes (ns : Namespace) (ps : List String) (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (profile p inc w hr hd ns ps).code (profile p inc w hr hd ns ps).ready
      (meaning p inc hr hd ns ps δ) :=
  Read.Mixed.realizes_onTypes hd rfl (Read.Combined.Under.realizes p inc ⟨w, hr, hd⟩ ns δ)

theorem denotes {f : Extension w v} {s d pub} {x : Header (p.classes.trans inc) f s d pub}
    (b : Body (profile p inc) x) {c : v.frag.Const x.q.lower} (hc : v.lookup x.key = some ⟨x.q.lower, c⟩)
    (δ : TyEnv x.sig.params.length) (xs : @Env _ _ w.types δ (x.q.domains Ty.param)) :
    letI := w.types
    Curried.uncurry δ _ x.sig.result (v.runtimeAt f.types_eq _ c δ) xs =
      b.result.tree.denote w.runtime δ (meaning p inc x.on x.types s.visible x.sig.params δ)
        (Linked.namedValues x.q xs) :=
  b.denotes hc δ _ (realizes p inc x.on x.types s.visible x.sig.params δ) xs

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Under
