module

public import Silmaril.Logic.Lem.Library.Basic.Defs
public import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Proofs.Logic.Lem.Library.Basic

/-! # Exact comparison laws in the final linked world -/

public section
namespace Silmaril.Logic.Lem.Library.Basic
open Core Elaboration

variable {w v : World} {o : Op}

theorem Op.Realized.map (f : Extension w v) (h : o.Realized w.frame) : o.Realized v.frame :=
  Proofs.realized f h

/-- Inclusion permits installation. Inversion additionally needs to
exclude competing policies at the indicated job, including step rules. -/
@[expose] def Governed (r : Rules) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∀ w v, (r.declaration w s d p v ∨ ∃ cs, r.declarationStep w s d p v cs) →
    (rules r.target).declaration w s d p v

theorem Governed.self {t s d p} : Governed (rules t) s d p :=
  fun _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad

/-- An unavailable pair specification has no runtime effect. -/
theorem Declaration.pair_iff {t s x ty before after} :
    Declaration t before s (.spec x none ty) pairSite after ↔
      Specifies s .pairBy (.spec x none ty) ∧ before.lookup Op.pairBy.key = none ∧ after = before := by
  constructor
  · intro h; cases h with | unavailable spec absent => exact ⟨spec, absent, rfl⟩
  · rintro ⟨spec, absent, rfl⟩; exact .unavailable spec absent

theorem installed {r D fs s d} (b : DevelopmentWith r D fs) (only : Governed r s d structuralSite)
    (job : Job.install s d structuralSite ∈ b.files.jobs) :
    Adapter.prover r.target = true ∧ Specifies s .structural d.val ∧ Op.structural.Realized b.world.frame :=
  Proofs.installed b only job

/-- Applies through re-exports. The equation is universal in the
pointed type parameters, even when they have no executable equality. -/
theorem Op.Realized.shallow {r D fs path} {b : DevelopmentWith r D fs}
    (h : o.Realized b.world.frame) (u : Shallow.Value b path o.scheme) (key : u.key = o.key)
    (δ : TyEnv o.scheme.arity) : o.Law δ (u.apply δ) := by
  obtain ⟨c, found, law⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (u.found.symm.trans ((congrArg b.world.lookup key).trans found)))).2
  exact (Proofs.lawAt _ δ).mpr (law δ)

end Silmaril.Logic.Lem.Library.Basic
