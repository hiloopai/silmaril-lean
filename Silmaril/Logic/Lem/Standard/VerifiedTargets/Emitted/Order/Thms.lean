module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Equations
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Order

/-! # Comparing the generated ordering operations with checked match trees -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order

open Core

/-- The proposed wildcard has two occurrences in the output. The
comparison reconstructs both, so it detects a change even to a branch
that the concrete scrutinee does not select. -/
def propose (wrapped : Bool) : {j : Nat} → Core.Linked fragment 0 j → Core.Linked fragment 0 j
  | _, .app (.app (.app (.app (.global ⟨_, .op .first, _⟩) x) l) _) g =>
    .app (.app (.app (.global (ref (.greater wrapped))) x) l) g
  | _, .app (.app (.app (.app (.global ⟨_, .op .last, _⟩) l) _) g) x =>
    .app (.app (.app (.global (ref (.greater wrapped))) x) l) g
  | _, .app f x => .app (propose wrapped f) (propose wrapped x)
  | _, .lam a x => .lam a (propose wrapped x)
  | _, x => x

theorem realizes {w : Elaboration.World} (L : Inputs w) (ok : w.rules.isSome) (isa : Bool) (x : Ref fragment 0) :
    Emitted.realizes (source L) w.runtime (native isa) (model L.view) x :=
  Proofs.realizes L ok isa x

def reader {t ss} (d : Standard.Linked t ss) (L : Inputs d.development.world) : ClaimTable d.development.world fragment :=
  let isa := t == .isabelle
  { names := table isa, compare := Ground.symbolEq
    left := source L, right := native isa, model := model L.view
    law := realizes L (by rw [d.development.files.extension.rules_eq]; rfl) isa
    proposals := fun v => [propose false v, propose true v] }

def reader? {t ss} (d : Standard.Linked t ss) : Option (ClaimTable d.development.world fragment) :=
  (inputs? d).map (reader d)

/-- One constructor schedule handles every observation of this table. -/
theorem schedule {t ss k xs} {d : Standard.Linked t ss} {L : Inputs d.development.world}
    {q : Shallow.NamedClaim d.development k} (c : (reader d L).Observation q xs)
    (read : Instances d.development.world.types fragment) :
    Equation.check (reader d L).compare base (steps L.view read (t == .isabelle)) (Lem.ToHOL.refs c.checked.term) :=
  Equation.check_read c.checked.decoded (covers L.view read (t == .isabelle))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
