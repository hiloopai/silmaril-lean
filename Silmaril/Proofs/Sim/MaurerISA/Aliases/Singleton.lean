module

public import Silmaril.Sim.MaurerISA.Aliases.Defs
public import Silmaril.Sim.MaurerISA.RV64.Thms

public section

namespace Silmaril.Sim.MaurerISA.Proofs.Aliases

open Silmaril.Semantics

private theorem least_singleton (H : MaurerUB.Machine) (a b : H.A) (v x t : H.State)
    (post : H.State → Prop) :
    (H.least (fun _ : Unit => ⟨[a], v, post⟩)).step b x = some t ↔
      H.op a = H.op b ∧ v = x ∧ H.step a v = some t := by
  change MaurerWP.restrict H.computer.step
    (MaurerWP.footprint H.computer.step (H.requests (fun _ : Unit => ⟨[a], v, post⟩)))
    (H.op b) x = some t ↔ _
  rw [MaurerWP.restrict_step]
  simp [MaurerWP.footprint, MaurerUB.Machine.requests, MaurerWP.visits_cons, and_assoc]
  intro e h
  rw [MaurerUB.Machine.step, e, h]

variable {α σ ω : Type} (D : Bridge α σ ω) (a b : α) (v x t : Memory σ ω)

theorem indexed_step :
    (D.indexedLeast a v).step b x = some t ↔ a = b ∧ v = x ∧ D.decoded.step a v = t :=
  (least_singleton D.indexed a b v x t (fun s => s = D.decoded.step a v)).trans
    (and_congr_right fun _ => and_congr_right fun _ => ⟨Option.some.inj, congrArg some⟩)

theorem decoded_step :
    (D.decodedLeast a v).step b x = some t ↔
      D.decoded.op a = D.decoded.op b ∧ v = x ∧ D.decoded.step a v = t :=
  (least_singleton (MaurerUB.Machine.total D.decoded) a b v x t
    (fun s => s = D.decoded.step a v)).trans
      (and_congr_right fun _ => and_congr_right fun _ => ⟨Option.some.inj, congrArg some⟩)

theorem observes {H : MaurerUB.Machine} {i : H.A} {s u : H.State} {r : Bool}
    (step : H.step i s = some u) (cell : u.val (H.cell i) = H.encode r) :
    ObservesOne H i s u r := by
  refine ⟨(MaurerWP.run_singleton ..).trans step, ?_⟩
  simp only [MaurerUB.Machine.replies, step, Option.bind_some, Option.map_some,
    (H.read_eq_iff i u r).mpr cell]

end Silmaril.Sim.MaurerISA.Proofs.Aliases
