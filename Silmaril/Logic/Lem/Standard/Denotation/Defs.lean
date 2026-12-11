module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Check

/-! # Source meaning at the original Lem installation, with variable imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration CrossTarget.Scheduled

variable {t : Surface.Target} {ss : Sources} {d : CrossTarget.Spine t ss}
  {k : Key} {a : Origin d k}

/-- One reading of the original declaration, fixed *before* quantifying
over models. A mixed body keeps the typed child of the whole policy. -/
inductive RHS (x : Input a) : Bool → Type where
  | direct (B : Classes.Backend a.site.before.frag) (u : Body (Classes.source a.site.before.frag) a.q.plain)
      (table : Classes.Adapter.Installed a.site.before a.site.prior.context.factories B.instances)
      (source : Classes.Adapter.Admitted a.site.before a.site.prior.context a.site.scope.visible x.rhs x.spec B a.q u) :
      RHS x false
  | mixed (u : Term a.site.before.frag a.q.ctx a.q.plain.body) (c : DeclPremise a.site.before.frag)
      (source : Classes.Adapter.ChildOf a.site.scope.visible x.params (Classes.Adapter.slots a.q) x.rhs.val u c)
      (checked : c.Lowered (w := a.site.before)) : RHS x true

/-- The direct route evaluates selected evidence trees, independently of
dictionary insertion. The mixed route interprets the original checked
child with the source dictionaries in their lexical slots. -/
def RHS.denotes {x : Input a} {m : Bool} (r : RHS x m) {T : TypeModel} (M : Model a.site.before.frag)
    (δ : TyEnv a.q.plain.arity) (ds : Env δ (a.q.domains Ty.param)) (v : Val δ a.q.plain.body) : Prop :=
  match r with
  | .direct B u .. => Classes.Denotes M B.instances δ (a.q.arguments ds) u (fun i => i.elim0) v
  | .mixed u .. => v = u.eval M δ (Indreln.Binders.extend (fun i => i.elim0) ds)

/-- Only the data operations used for dictionary packing and projection
must have their usual meaning. The nominal carriers may vary. -/
def HasData (w : World) (N : Interpretation w.frag) : Prop :=
  letI := N.types
  N.terms.reduct w.data = Data.model

variable {n : Nat} {T : TypeModel}

/-- View a specialized value at the assignment of the defining scheme. -/
def atScheme {l} (u : Ty l) (σ : Fin l → Ty n) (δ : TyEnv n) :
    Val δ (u.subst σ) → Val (fun i => (σ i).denote δ) u :=
  cast (congrArg HOL.Pointed.carrier (u.denote_subst σ δ))

theorem domain_subst (q : Classes.Qualified) (σ : Fin q.plain.arity → Ty n) (i) :
    (q.domains Ty.param i).subst σ = q.domains σ i :=
  (q.needs.get i).cls.subst_dict _ σ

/-- No permutation or second instance search takes place at a call. -/
def arguments (q : Classes.Qualified) (σ : Fin q.plain.arity → Ty n) (δ : TyEnv n)
    (ds : Env δ (q.domains σ)) : Env (fun i => (σ i).denote δ) (q.domains Ty.param) :=
  fun i => atScheme _ σ δ ((domain_subst q σ i).symm ▸ ds i)

end Silmaril.Logic.Lem.Standard.Denotation

namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration CrossTarget.Scheduled
variable {t : Surface.Target} {ss : Sources} {d : CrossTarget.Spine t ss}
  {k : Key} {a : Origin d k} {x : Input a} {m : Bool}

/-- Evaluate the source in the lexical reduct, but read the implementation
at the *final* canonical symbol. Quantification includes phantom parameters. -/
def RHS.Agrees (r : RHS x m) (N : Interpretation d.world.frag) : Prop :=
  letI := N.types
  ∀ δ ds v, r.denotes (N.terms.reduct a.site.through.hom) δ ds v ↔
    v = Curried.uncurry δ (a.q.domains Ty.param) a.q.plain.body (N.terms _ a.final δ) ds

end Silmaril.Logic.Lem.Standard.Denotation
