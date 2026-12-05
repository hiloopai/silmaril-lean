module

import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.SameLoc.Defs
meta import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
meta import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
meta import Silmaril.Cerberus.Bmc.SameLoc.Defs

namespace Silmaril.Tests.Cerberus.BmcScalarRfScript

open Silmaril.Cerberus Silmaril.Logic.Smt
open Bmc.CoreVariadic Bmc.Preexec Bmc.PreexecCat
open Bmc.ScalarRfSmt Bmc.ScalarRfScript

-- A finite fixture with one weak-negative copy and a distinct supplied RF
-- source. Not a Core execution or a proof that the object was initialized.
private def p : Preexecution Unit :=
  ⟨[], [⟨5, .neg, fun _ => true, "read"⟩, ⟨12, .pos, fun _ => true, "copy"⟩,
    ⟨26, .pos, fun _ => true, "RF source"⟩], [], [], [], [], []⟩

private def m : Bmc.CoreActionMetadata.Generated Unit :=
  ⟨p, [([0], ⟨5, .neg, .load .relaxed⟩), ([1], ⟨12, .pos, .store .relaxed⟩),
    ([2], ⟨26, .pos, .store .relaxed⟩)], rfl⟩

private def table : CopyTable m [(5,12)] where
  pairs := [(⟨0, by decide⟩, ⟨1, by decide⟩)]
  exactIds := rfl
  kinds := by
    intro pair h
    have he := List.mem_singleton.mp h
    subst pair
    exact ⟨rfl, rfl⟩

private def read : Vertex m.preexec := ⟨0, by decide⟩
private def dest : Vertex m.preexec := ⟨1, by decide⟩
private def src : Vertex m.preexec := ⟨2, by decide⟩

-- Supplied evaluated four-byte spans. The selected RF source shares the
-- read's base and the copy destination is at a different location.
private def spans (i : Vertex m.preexec) : Bmc.SameLoc.Span :=
  if i == dest then ⟨⟨108⟩, ⟨111⟩⟩ else ⟨⟨100⟩, ⟨103⟩⟩

private def sites : Sites (ids m.preexec).length := fun i =>
  some ⟨.int, (spans i).base.index, -128, 127⟩

private def fixed : Bmc.WitnessSmt.Fixed (ids m.preexec).length :=
  let loc := Bmc.SameLoc.build (fun i => (m.entry i).form.kind) spans
  onPreexec m () (fun _ => .ordinary 1) (loc.getD (fun _ _ => false))
    ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩

private def choices : Bmc.WitnessSmt.Choices (ids m.preexec).length := ⟨fun _ => src, fun i => i.val + 1⟩

private def values (r d s : Int) : ScalarValues (ids m.preexec).length :=
  ⟨fun i => if i == read then some r else none,
    fun i => if i == dest then some d else if i == src then some s else none⟩

private def combined := script table sites fixed

example : combined.wellFormed = true ∧ combined.wellSorted = true :=
  ⟨script_wellFormed table sites fixed, script_wellSorted table sites fixed⟩

-- Check the value blocks and the base witness in the distinct-source
-- fixture. The two-vertex regression evaluates full script satisfaction.
private def check (vals : ScalarValues (ids m.preexec).length) : Bool × Bool :=
  let ρ := encode choices vals
  let terms := inputs fixed.active
  let holds := fun ts : List Term =>
    ts.all (fun t => t.eval (declarations (ids m.preexec).length) ρ == some (.bool true))
  (holds (rfAssertions sites fixed terms), holds (Bmc.CoreCopySmt.assertions table terms))

#guard choices.rf read != dest && p.data.isEmpty
#guard (let gate := gateFixed sites fixed; (gate.witness choices).check gate.active gate.initial)
#guard check (values (-7) (-7) (-7)) == (true, true)
#guard check (values (-7) (-7) (-8)) == (false, true)
#guard check (values (-7) (-8) (-7)) == (true, false)

end Silmaril.Tests.Cerberus.BmcScalarRfScript
