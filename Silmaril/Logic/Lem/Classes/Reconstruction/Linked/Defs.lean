module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Body
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms

/-! # Original installation jobs for public Lem definitions with class constraints -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Linked
open Core Lem.Reconstruction.Expression Indreln.Binders
open Elaboration (Key)
open CrossTarget (Spine)

abbrev qualified (sig : Elaboration.Signature) (needs : List (Requirement sig.params.length)) : Qualified :=
  ⟨sig.scheme, needs⟩

private theorem depth_eq (k d : Nat) : depth k d = k + d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [depth, ih, Nat.succ_add, Nat.add_assoc]

theorem slots_depth (q : Qualified) : depth 0 q.needs.length = (Adapter.slots q).length := by
  simp [Adapter.slots, depth_eq]

/-- The telescope is introduced outermost dictionary first. At index
zero the reader sees the last dictionary, exactly as in the linker. -/
def locals (q : Qualified) : Ctx q.plain.arity (Adapter.slots q).length :=
  slots_depth q ▸ q.ctx

def namedTerm {F : Fragment} (q : Qualified) (u : Term F q.ctx q.plain.body) :
    Term F (locals q) q.plain.body :=
  (slots_depth q).rec (motive := fun _ h => Term F (h ▸ q.ctx) q.plain.body) u

def namedValues {T : TypeModel} (q : Qualified) {δ : TyEnv q.plain.arity}
    (xs : @Env _ _ T δ (q.domains Ty.param)) : Env δ (locals q) :=
  (slots_depth q).rec (motive := fun _ h => Env δ (h ▸ q.ctx)) (extend (fun i => i.elim0) xs)

variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Spine t ss)
    (path : Key) (sig : Elaboration.Signature) (needs : List (Requirement sig.params.length))

/-- Link the public spelling to the actual installation and its
preceding frame. Equality of the lowered Core scheme alone cannot
justify the names and order of the original constraints. -/
structure Source where
  value : Shallow.Value d.development path (qualified sig needs).lower
  origin : CrossTarget.Scheduled.Origin d value.key
  job : CrossTarget.Scheduled.Original origin
  params : job.source.params = sig.params
  scheme : origin.q = qualified sig needs

def source? (fuel := 512) : Option (Source d path sig needs) := do
  let some v := Shallow.value? d.development path (qualified sig needs).lower | none
  let origin ← CrossTarget.Scheduled.origin? d v.key
  if h : origin.q = qualified sig needs then
    let .ok job := origin.check fuel | none
    if p : job.source.params = sig.params then return ⟨v, origin, job, p, h⟩ else none
  else none

variable {d path sig needs} (u : Source d path sig needs)

abbrev Source.world := u.origin.site.before
abbrev Source.ns := u.origin.site.scope.visible
abbrev Source.rhs := u.job.source.rhs
abbrev Source.context := u.origin.site.prior.context

def Source.term : Elaboration.Body u.world.frag (qualified sig needs).lower :=
  u.scheme ▸ u.job.body.term

variable {X : Forms sig.params}
    (code : Handler X (Site.Code u.world.frag)) (ok : Condition X u.world.frag)

/-- The exact term in the preceding frame is the abstraction of the
open tree. Later instances and expansions have no role in selection. -/
structure Definition where
  opened : {v : Term u.world.frag (qualified sig needs).ctx sig.result //
    abstractArgs ((qualified sig needs).domains Ty.param) v = u.term}
  result : Read.Result u.world u.ns code ok
    (Adapter.slots (qualified sig needs)) (locals (qualified sig needs)) u.rhs.val
    (namedTerm (qualified sig needs) opened.val)

/-- Other components may supply forms and handlers for this precise
installation site. They must reconstruct each child independently. -/
def Source.read? (ext : Read.Step u.world u.ns code ok) (fuel : Nat) :
    Option (Definition u code ok) := do
  let q := qualified sig needs
  let some v := openArgs? (a := sig.result) (q.domains Ty.param) u.term | none
  let a ← Read.read u.world u.ns code ok ext fuel (Adapter.slots q) (locals q)
    u.rhs.val (namedTerm q v.val)
  return ⟨v, a⟩

end Silmaril.Logic.Lem.Classes.Reconstruction.Linked
