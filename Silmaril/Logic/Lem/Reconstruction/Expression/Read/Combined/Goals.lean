module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms

/-! # Reading an original claim before any later instance or inline installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
open Core Elaboration

variable {target : Surface.Target} {ss : Sources} (d : Standard.Linked target ss)
  (q : Obligation d.development.world)

def origin : Mixed.WorldAt d.prepared.rules d.prepared.types :=
  ⟨q.origin, q.extension.rules_eq.symm.trans d.development.files.extension.rules_eq,
    q.extension.types_eq.symm.trans d.development.files.extension.types_eq⟩

/-- Original claim matrix. `ClaimBody.matrix_scope` accounts for every
binder removed from the located proposition by universal closure. -/
abbrev Goal :=
  Result q.origin q.scope (At.code d.prepared (origin d q) q.body.params q.scope)
    (At.ready d.prepared (origin d q) q.body.params q.scope)
    q.body.locals q.body.ctx q.body.matrix q.body.checked.term

def goal? (fuel := 256) : Option (Goal d q) :=
  At.reader d.prepared (origin d q) q.body.params q.scope fuel
    q.body.locals q.body.ctx q.body.matrix q.body.checked.term

namespace Goal
variable {d q} (u : Goal d q)

include u in
theorem lowers : Lowers q.origin q.scope q.body.params q.body.locals q.body.ctx q.body.matrix
    .bool q.body.checked.term.erase :=
  Result.lowers u (At.licensed d.prepared (origin d q) q.scope)

noncomputable def value (δ : TyEnv q.body.params.length) :
    @Env _ _ d.prepared.types δ q.body.ctx → Bool :=
  letI := d.prepared.types
  u.tree.denote (At.runtime d.prepared (origin d q)) δ (At.meaning d.prepared (origin d q) q.scope δ)

theorem eval (δ : TyEnv q.body.params.length) :
    letI := d.prepared.types
    q.body.checked.term.eval (At.runtime d.prepared (origin d q)) δ = value u δ :=
  let ops := At.constructors d.prepared (origin d q)
  Result.eval u ops.1 ops.2 (At.realizes d.prepared (origin d q) q.scope δ)

private theorem runtimeAt_eq (w : World) {D : TypeModel} (h : w.types = D) :
    Development.runtime w = ⟨D, w.runtimeAt h⟩ := by cases h; rfl

/-- Truth of the linked sentence, including universal closure over
every type assignment and local value. A successful read alone says
nothing about which side of the equivalence holds. -/
theorem holds_iff :
    q.sentence.holds (Development.runtime d.development.world) ↔ ∀ δ ρ, value u δ ρ = true := by
  rw [Development.obligation_origin, ← q.body.checked_close, runtimeAt_eq q.origin (origin d q).types_eq]
  exact forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true) (congrFun (eval u δ) ρ))

universe U V
theorem target_iff {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}}
    (c : Silmaril.Inst.Comorphism Core.institution B) (N : B.Mod (c.sig d.development.world.frag))
    (model : c.mod _ N = Development.runtime d.development.world) :
    (B.I.obj _).Sat N (c.sen _ q.sentence) ↔ ∀ δ ρ, value u δ ρ = true :=
  ((c.ρ.app _).sat N _).trans ((iff_of_eq (congrArg q.sentence.holds model)).trans (holds_iff u))

theorem hol4_iff (V : HOL4.FromLem.Family.Supply) :
    HOL4.FromLem.Family.family.holds (Development.runtime d.development.world)
      (HOL4.FromLem.Family.sentence V q.sentence) ↔ ∀ δ ρ, value u δ ρ = true :=
  target_iff u (HOL4.FromLem.Family.lower V) (Development.runtime d.development.world) rfl

theorem isabelle_iff :
    (ToIsabelle.translate q.sentence).holds (ToIsabelle.expand (Development.runtime d.development.world)) ↔
      ∀ δ ρ, value u δ ρ = true :=
  target_iff u ToIsabelle.comorphism _ (ToIsabelle.restrict_expand _)

end Goal
end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
