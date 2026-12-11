module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.View

/-! # Check a class body at the original dictionary telescope -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Core Elaboration
open Classes.Adapter (binding replacement definitionNames Spec)

variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {a : Origin d k}

/-- The plain interface and the dictionary telescope come from the
original declaration. Never manufacture a val for an inferred scheme. -/
structure Input (a : Origin d k) where
  name : Surface.Name
  rhs : Surface.Expr
  source : binding a.site.decl.val = some (name, rhs)
  ordinary : replacement a.site.scope a.site.decl.val = none
  key : a.site.scope.key (Classes.Adapter.primary a.site.scope name) = k
  pub : a.site.pub = definitionNames (Classes.Adapter.primary a.site.scope name)
  params : List String
  signature : a.site.prior.spec a.site.scope (Classes.Adapter.primary a.site.scope name) = some (params, a.q) ∨
    a.site.prior.spec a.site.scope (Classes.Adapter.primary a.site.scope name) = none ∧
    params = inferredNames a.q.plain.arity ∧ ∀ i : Fin a.q.plain.arity, i.val ∈ Classes.parameters a.q.plain

def Origin.input? (a : Origin d k) : Option (Input a) :=
  let s := a.site.scope
  match h : binding a.site.decl.val with
  | none => none
  | some (x, rhs) =>
    if ok : (replacement s a.site.decl.val).isNone ∧ s.key (Classes.Adapter.primary s x) = k ∧
        a.site.pub = definitionNames (Classes.Adapter.primary s x) then
      have hr := Option.isNone_iff_eq_none.mp ok.1
      match spec : a.site.prior.spec s (Classes.Adapter.primary s x) with
      | some (ps, q) =>
        if e : q = a.q then some ⟨x, rhs, h, hr, ok.2.1, ok.2.2, ps, .inl (e ▸ spec)⟩ else none
      | none =>
        if used : ∀ i : Fin a.q.plain.arity, i.val ∈ Classes.parameters a.q.plain then
          some ⟨x, rhs, h, hr, ok.2.1, ok.2.2, _, .inr ⟨spec, rfl, used⟩⟩
        else none
    else none

def Input.spec (x : Input a) : Option Spec := a.site.prior.spec a.site.scope (Classes.Adapter.primary a.site.scope x.name)

/-- The key recorded at installation includes the original tuple
arity. Recover signed keys only in the namespace of this job. -/
def Input.group (x : Input a) : Check (Option (Shape.Scheme a.q.plain)) :=
  if x.spec.isSome then Classes.Adapter.expectedKey a.site.scope.visible (some k) a.q.plain x.rhs.span
  else .ok ((a.site.post.context.inferred.lookup k).bind (·.at? a.q.plain))

/-- A missing expectation is sufficient only on an unambiguous type. -/
def Input.grouping? (x : Input a) : Option Shape.Binding := do
  let g ← x.group.toOption
  let key ← g <|> Shape.recover a.q.plain.body
  return ⟨a.q.plain, key⟩

def Input.context (_x : Input a) (w : World) (hr : w.rules = some d.policy) :=
  (Classes.Adapter.inventory (d.classes.readNotes hr) a.site.scope.visible).context

/-- The same child checker as the mixed installer, with no changes to
the parameter names, expected grouping, local slots or their order. -/
def Input.child (x : Input a) (w : World) (hr : w.rules = some d.policy) (hd : w.types = d.types)
    (fuel : Nat) (g : Option (Shape.Scheme a.q.plain)) :=
  let ns := a.site.scope.visible
  let go := fun ps => synthGroup w (d.hooks.runGroup w hr hd) ns ps fuel
  Classes.Adapter.checkChild go (x.context w hr) x.params (Classes.Adapter.slots a.q) x.rhs
    a.q.ctx a.q.plain.body g

/-- Keep the checker equations as well as the typed judgments. -/
inductive CheckedAt (x : Input a) (w : World) (hr : w.rules = some d.policy) (hd : w.types = d.types)
    (fuel : Nat) : Bool → Body w.frag a.q.lower → Prop where
  | direct {b} (h : Classes.Adapter.Defines w (x.context w hr) a.site.scope.visible x.rhs x.spec ⟨a.q, b⟩) :
      Classes.Adapter.definition w (x.context w hr) a.site.scope.visible x.rhs x.spec fuel (some k) = .ok ⟨_, h⟩ →
      CheckedAt x w hr hd fuel false b
  | mixed {g u c} (h : Classes.Adapter.ChildOf a.site.scope.visible x.params (Classes.Adapter.slots a.q) x.rhs.val u c ∧
        c.Lowered (w := w)) :
      (∃ rs, Classes.Adapter.Installed w (x.context w hr).factories rs) →
      x.group = .ok g → x.child w hr hd fuel g = .ok ⟨(u, c), h⟩ →
      CheckedAt x w hr hd fuel true (Classes.abstractArgs (a.q.domains Ty.param) u)

structure Reading (x : Input a) (w : World) (hr : w.rules = some d.policy) (hd : w.types = d.types)
    (fuel : Nat) where
  mixed : Bool
  term : Body w.frag a.q.lower
  checked : CheckedAt x w hr hd fuel mixed term

def Input.read (x : Input a) (w : World) (hr : w.rules = some d.policy) (hd : w.types = d.types)
    (fuel : Nat) : Check (Reading x w hr hd fuel) :=
  match h : Classes.Adapter.definition w (x.context w hr) a.site.scope.visible x.rhs x.spec fuel (some k) with
  | .ok ⟨⟨q, b⟩, law⟩ =>
    if eq : q = a.q then by
      subst q
      exact .ok ⟨false, b, .direct law h⟩
    else reject x.rhs.span "changed class or dictionary order"
  | .error _ =>
    match hg : x.group with
    | .error e => .error e
    | .ok g =>
      match hu : x.child w hr hd fuel g with
      | .error e => .error e
      | .ok ⟨(u, c), law⟩ =>
        match Classes.Adapter.load w (x.context w hr).factories with
        | none => reject x.rhs.span "cannot load the ordered factory table"
        | some rs => .ok ⟨true, _, .mixed law ⟨rs.val, rs.property⟩ hg hu⟩

/-- On the class path use the independent dictionary interpretation.
On the mixed path the source judgment is lowering under the full
policy, with the selected dictionary slots bound around the child. -/
def Input.Meaning (x : Input a) (w : World) (hr : w.rules = some d.policy) (mixed : Bool)
    (f : (δ : TyEnv a.q.lower.arity) → @Val _ w.types δ a.q.lower.body) : Prop :=
  letI := w.types
  let q := a.q
  let ctx := x.context w hr
  let ns := a.site.scope.visible
  if mixed then
    (∃ rs, Classes.Adapter.Installed w ctx.factories rs) ∧
    ∃ (u : Term w.frag q.ctx q.plain.body) (c : DeclPremise w.frag),
      Classes.Adapter.ChildOf ns x.params (Classes.Adapter.slots q) x.rhs.val u c ∧ c.Lowered (w := w) ∧
      ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)),
        Curried.uncurry δ (q.domains Ty.param) q.plain.body (f δ) ds =
          u.eval w.runtime δ (Indreln.Binders.extend (fun i => i.elim0) ds)
  else
    ∃ (B : Classes.Backend w.frag) (u : Body (Classes.source w.frag) q.plain),
      Classes.Adapter.Installed w ctx.factories B.instances ∧
      Classes.Adapter.Admitted w ctx ns x.rhs x.spec B q u ∧
      ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)) v,
        Classes.Denotes w.runtime B.instances δ (q.arguments ds) u (fun i => i.elim0) v ↔
        v = Curried.uncurry δ (q.domains Ty.param) q.plain.body (f δ) ds

end Silmaril.Logic.Lem.CrossTarget.Scheduled
