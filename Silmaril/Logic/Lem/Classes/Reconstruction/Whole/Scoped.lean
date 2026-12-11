module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Install
public import Silmaril.Logic.Lem.Classes.Reconstruction.Received.Read
public import Silmaril.Logic.Lem.Pattern.Source.Completion.Whole
public import Silmaril.Logic.Lem.Pattern.Source.Binding.Thms

/-! # File-scoped completion in dictionary-abstracted value bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Scoped
open Core Elaboration Lem.Reconstruction.Expression
open Pattern.Source
open Lem.Reconstruction.Whole (InstallReaderAt)

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules}
    (inc : Component p.rules r p.types) (root : String)

theorem exposes (w : World) (ns : Namespace) (ps : List String) :
    Binding.Exposes (Completion.Extra p inc w ns ps root) := by
  intro q n qs tag; cases tag with
  | pat _ _ _ h => exact Pattern.Source.binding_exposes _ h
  | action _ _ _ _ h => obtain ⟨ls, Γ, e, a⟩ := q; cases h <;> trivial

/-- Use the same extended forms and file restriction as ordinary expression jobs. -/
def completed (w : World) (ns : Namespace) (ps : List String) : Expressions w ns ps :=
  { forms := Completion.Scoped.forms p inc w ns ps root
    code := Completion.Scoped.code p inc w ns ps root
    ready := Completion.Scoped.ready p inc w ns ps root
    exposes := Binding.Exposes.sum (Read.Combined.Guarded.binding_exposes p w ns ps) (exposes p inc root w ns ps)
    licensed := Completion.Scoped.licensed p inc w ns ps root }

theorem received_exposes {w ctx ns ps} : Binding.Exposes (Received.Form w ctx ns ps) := by
  intro q n qs tag; cases tag; trivial

def profile : Profile r p.types := fun w on _ ns ps =>
  let cls := p.classes.trans inc
  let ctx := (Adapter.inventory (cls.readNotes on) ns).context
  let refs : Expressions w ns ps := ⟨Received.Form w ctx ns ps, Received.code, Received.ready,
    received_exposes, Received.licensed cls on rfl⟩
  refs.sum (completed p inc root w ns ps)

variable {w v : World} (hr : w.rules = some r) (hd : w.types = p.types)
    (ns : Namespace) (ps : List String)

/-- Try a grouped operand before a constructor proposal which would
lose the receiving domain on descent to the bare identifier. -/
def proposer (hooks : Hooks (some r) p.types) (allow : Completion.Permit p.patterns r)
    (miss : Option (Completion.Point p r)) (fuel : Nat) :
    Read.Proposer w (profile p inc root w hr hd ns ps).code (profile p inc root w hr hd ns ps).ready :=
  let ctx := (Adapter.inventory ((p.classes.trans inc).readNotes hr) ns).context
  let std := Read.Combined.Guarded.proposerWith p w ns ps inc hr hd fuel hooks
  let opt := Completion.Extra.proposer p inc w hr hd ns ps root hooks allow miss fuel
  (Received.proposer w ctx ns fuel).sum (std.sum opt)

def install (hooks : Hooks (some r) p.types) (allow : Completion.Permit p.patterns r)
    (miss : Option (Completion.Point p r) := none) (fuel := 256) :
    InstallReaderAt (lawWith (p.classes.trans inc) (profile p inc root)) (some r) p.types :=
  installWith (p.classes.trans inc) (profile p inc root)
    (fun _ on eq names params => (proposer p inc root on eq names params hooks allow miss fuel).step) fuel

noncomputable def meaning (δ : TyEnv ps.length) :
    Handler (profile p inc root w hr hd ns ps).forms (@Site.Value ps w.types δ) :=
  letI := w.types
  Handler.sum (Received.meaning w.runtime δ) (Completion.Scoped.meaning p inc w ns ps root δ)

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (profile p inc root w hr hd ns ps).code (profile p inc root w hr hd ns ps).ready
      (meaning p inc root hr hd ns ps δ) :=
  letI := w.types
  Realizes.sum (Received.realizes w.runtime δ (w.dataLaw (by simp [hr])))
    (Completion.Scoped.realizes p inc w ns ps root δ)

theorem denotes {f : Extension w v} {s d pub} {x : Header (p.classes.trans inc) f s d pub}
    (b : Body (profile p inc root) x) {c : v.frag.Const x.q.lower} (hc : v.lookup x.key = some ⟨x.q.lower, c⟩)
    (δ : TyEnv x.sig.params.length) (xs : @Env _ _ w.types δ (x.q.domains Ty.param)) :
    letI := w.types
    Curried.uncurry δ _ x.sig.result (v.runtimeAt f.types_eq _ c δ) xs =
      b.result.tree.denote w.runtime δ (meaning p inc root x.on x.types s.visible x.sig.params δ)
        (Linked.namedValues x.q xs) :=
  b.denotes hc δ _ (realizes p inc root x.on x.types s.visible x.sig.params δ) xs

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Scoped
