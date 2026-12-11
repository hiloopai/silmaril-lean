module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Equations
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Operations

/-! # Checking a ground Maybe observation on both targets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options
open Core

/-- Recover source abbreviations without inspecting the expected truth
value. Every proposal goes back through both expression checks. -/
def propose (tags : Bool) : {j : Nat} → Core.Linked fragment 0 j → Core.Linked fragment 0 j
  | _, .app (.global ⟨_, .op .neg, _⟩) (.app (.app (.global ⟨_, .op .eq, _⟩) x) y) =>
    if tags && (match y with | .global ⟨_, .op .absent, _⟩ => true | _ => false) then
      .app (.global (ref .isJust)) (propose tags x)
    else .app (.app (.global (ref .ne)) (propose tags x)) (propose tags y)
  | _, .app (.app (.global ⟨_, .op .eq, _⟩) x) (.global ⟨_, .op .absent, _⟩) =>
    if tags then .app (.global (ref .isNothing)) (propose tags x)
    else .app (.app (.global (ref .eq)) (propose tags x)) (.global (ref .absent))
  | _, .app (.app (.app (.global ⟨_, .op .first, _⟩) x) a) f =>
    .app (.app (.app (.global (ref .cases)) (propose tags a)) (propose tags f)) (propose tags x)
  | _, .app f x => .app (propose tags f) (propose tags x)
  | _, .lam a x => .lam a (propose tags x)
  | _, x => x

/-- All the selected operations have independent meanings, including
map and bind for every supplied function on the Boolean payload. -/
theorem realizes {w : Elaboration.World} (L : Inputs w) (ok : w.rules.isSome) (isa : Bool) (x : Ref fragment 0) :
    Emitted.realizes (source L) w.runtime (native isa) (model L.view) x :=
  (Proofs.source_law L ok x).trans (Proofs.native_law L.view isa x).symm

def reader {t ss} (d : Standard.Linked t ss) (L : Inputs d.development.world) : ClaimTable d.development.world fragment :=
  let isa := t == .isabelle
  {
    names := table isa, compare := Ground.symbolEq,
    left := source L, right := native isa, model := model L.view
    law := realizes L (by rw [d.development.files.extension.rules_eq]; rfl) isa
    proposals := fun v =>
      let outer : Core.Linked fragment 0 0 := match v with
        | .app neg x => .app neg (propose true x)
        | x => x
      [propose false v, propose true v, outer]
  }

def reader? {t ss} (d : Standard.Linked t ss) : Option (ClaimTable d.development.world fragment) :=
  (inputs? d).map (reader d)

/-- One constructor schedule handles every observation of this table. -/
theorem schedule {t ss k xs} {d : Standard.Linked t ss} {L : Inputs d.development.world}
    {q : Shallow.NamedClaim d.development k} (c : (reader d L).Observation q xs)
    (read : Instances d.development.world.types fragment) :
    Equation.check (reader d L).compare base (steps L.view read (t == .isabelle)) (Lem.ToHOL.refs c.checked.term) :=
  Equation.check_read c.checked.decoded (covers L.view read (t == .isabelle))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options
