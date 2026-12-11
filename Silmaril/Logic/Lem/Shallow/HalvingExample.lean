module

import Silmaril.Logic.Lem.Shallow.Halving
import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Recursion.NatMatch.Examples
meta import Lean.Util.CollectAxioms

/-! # Replay the pinned power declaration under the unchanged Standard policy

The small prelude and original declaration are in NatMatch.Examples.Power.
-/

namespace Silmaril.Logic.Lem.Shallow.HalvingExample
open Core Recursion.NatMatch
open scoped Halving
set_option maxRecDepth 40000

lem_halve cut := Standard.linkFiles .hol Examples.Power.files.val

noncomputable def batch := success cut.val (by lem_rfl)
noncomputable def linked := Standard.Linked.mk batch.val.1 ⟨_, Examples.Power.files.property, batch.val.2⟩

theorem exactLink : Standard.linkSources .hol _ = .ok linked :=
  Standard.linkSources_of_files Examples.Power.files.property (cut.property.trans batch.property)

noncomputable def fn := lem_export% linked.development ["Num", "gen_pow_aux"] ⟨1, Kind.square.type⟩
noncomputable def power (δ : TyEnv 1) :
    let A := (δ 0).carrier
    (A → A → A) → A → A → Nat → A := fn.apply δ

theorem once (δ : TyEnv 1) (m : (δ 0).carrier → (δ 0).carrier → (δ 0).carrier) (x y : (δ 0).carrier) :
    power δ m x y 1 = m x y := by lem_rfl

example (w : Elaboration.World) (on : w.rules.isSome) (key : Input w.frag .nat)
    (h : Halving.amount w on key = some 1) : ¬(halve w on key).isSome := by
  rw [Halving.halve_iff, h]; decide

run_cmd do
  for n in [``Halving.halve_iff, ``Halving.two, ``Halving.resume, ``cut, ``exactLink, ``once] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Shallow.HalvingExample
