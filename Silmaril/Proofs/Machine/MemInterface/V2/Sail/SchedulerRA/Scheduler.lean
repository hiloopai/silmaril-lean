module

public import Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Defs
import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.SchedulerRA.Access

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Proofs

open Silmaril.X86.MemoryModel.Tso
open SSA.RAModelBridge (Scheduler)

open scoped Pointwise
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {c : SSA.RAModelBridge.Config Nat X}
  {es : List (XEvent Nat)} {σ τ : Scheduler Nat X} {w g : SSA.Heap Nat} {u v : Mem}
  {b : RaceLadder.Model} {Q : Set (X × SSA.Heap Nat)}

private theorem unique {t : Nat} {cmd : Cmd V2.X86.x86Config}
    {r : Reply V2.X86.x86Config cmd} {e f : XEvent Nat}
    (h : Control.Observes t cmd r e) (k : Control.Observes t cmd r f) : e = f := by
  cases h <;> cases k <;> rfl

theorem schedule (ctrl : Visible.Runs (program root).schedule σ es τ) :
    Execution (Issue root) σ es τ := by
  obtain ⟨zs, h, rfl⟩ := ctrl
  induction h with
  | refl => exact .nil _
  | @stepL a z b zs c st _ ih =>
    cases z with
    | env => change a = b at st; subst a; exact ih
    | silent => exact False.elim st
    | effect t e =>
      obtain ⟨_, _, ⟨_, obs, issue⟩, obs'⟩ := st
      rw [unique obs obs'] at issue
      exact .cons issue ih

theorem runs (h : RaceLadder.Runs b (program root) c.pool τ u es v)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (ok : (∀ e ∈ es, mapped w e) ∨ ¬ SSA.RAModelBridge.Faults root c) :
    ∃ d, Execution (turn root) c es d ∧ SSA.RAModelBridge.Run root c ∅ d ∧ d.pool = τ ∧ agrees v d.mem.heap ∧
      (SSA.RAModelBridge.Certified root c → RaceLadder.Runs .sc (program root) c.pool τ u es v) := by
  obtain ⟨ctrl, s, mem, rfl⟩ := (RA.runs_iff ..).mp (RaceLadder.base_to_ra h)
  obtain ⟨d, steps, halt, heap, sc⟩ := execution (schedule ctrl) mem init eq ok
  exact ⟨d, steps, erase steps, halt, heap, fun hc => (Visible.sc_iff ..).mpr ⟨ctrl, sc hc⟩⟩

theorem correct_iff (correct : SSA.RAModelBridge.Correct root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w) :
    RaceLadder.Runs b (program root) c.pool τ u es v ↔
      RaceLadder.Runs .sc (program root) c.pool τ u es v := by
  refine ⟨fun h => ?_, RaceLadder.sc_to_base⟩
  obtain ⟨_, _, _, _, _, sc⟩ := runs h init eq (.inr correct.safe)
  exact sc correct.certified

theorem exit_post {x : X} (correct : SSA.RAModelBridge.Correct root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (h : RaceLadder.Runs b (program root) c.pool τ u es v) (done : τ.Done x) :
    ∃ d, SSA.RAModelBridge.Exits root c ∅ x d ∧ d.pool = τ ∧ agrees v d.mem.heap ∧
      ∃ (B : Finset Nat) (y : X) (h' w' : SSA.Heap Nat), SSA.Nom.Res.mk ∅ (x, d.mem.heap) = SSA.Nom.Res.mk B (y, w') ∧
        Disjoint B (SSA.Nom.supp g) ∧ SSA.Avoids B Q ∧ SSA.SepAlg.Join h' g w' ∧ (y, h') ∈ Q := by
  obtain ⟨d, _, run, pool, heap, _⟩ := runs h init eq (.inr correct.safe)
  have exits : SSA.RAModelBridge.Exits root c ∅ x d := ⟨run, pool.symm ▸ done⟩
  exact ⟨d, exits, pool, heap, correct.post _ _ _ exits⟩

theorem completion (total : SSA.RAModelBridge.Total root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (h : RaceLadder.Runs b (program root) c.pool τ u es v) :
    ∃ d, SSA.RAModelBridge.Run root c ∅ d ∧ d.pool = τ ∧ agrees v d.mem.heap ∧
      ¬ (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap ∧ ∃ B x f, SSA.RAModelBridge.Exits root d B x f := by
  obtain ⟨d, _, run, pool, heap, _⟩ := runs h init eq (.inr total.safe)
  exact ⟨d, run, pool, heap, total.unblocked _ _ run, total.completion _ _ run⟩

private theorem offer {e : XEvent Nat} (node : Issue root σ e τ) (ok : addressable e) :
    ∃ c r, Control.Observes e.thread c r e := by
  cases node with
  | @read i a b κ h =>
    obtain ⟨x, rfl⟩ := ok
    let t := SSA.Pool.tid root i
    obtain ⟨c, r, _, _, obs, he⟩ :=
      (BlockBridge.load_iff t x [.load t x.toNat [b]] [] _).mpr ⟨b, rfl, rfl⟩
    rw [← (List.cons.inj he).1] at obs; exact ⟨c, r, obs⟩
  | @write i a b κ h =>
    obtain ⟨x, rfl⟩ := ok
    let t := SSA.Pool.tid root i
    obtain ⟨c, r, _, _, obs, he⟩ :=
      (BlockBridge.store_iff t x b [.store t x.toNat [b]] [] _).mpr ⟨rfl, rfl⟩
    rw [← (List.cons.inj he).1] at obs; exact ⟨c, r, obs⟩

theorem realize (ctrl : Execution (Issue root) σ es τ) (ok : ∀ e ∈ es, addressable e) :
    Visible.Runs (program root).schedule σ es τ := by
  induction ctrl with
  | nil => exact ⟨[], .refl, rfl⟩
  | @cons _ _ _ e es st _ ih =>
    obtain ⟨zs, sched, eq⟩ := ih (fun x hx => ok x (.tail _ hx))
    obtain ⟨cmd, r, obs⟩ := offer st (ok e (.head _))
    exact ⟨.effect e.thread e :: zs, .stepL ⟨cmd, r, ⟨e, obs, st⟩, obs⟩ sched,
      congrArg (List.cons e) eq⟩

theorem exit_out {x : X} (correct : SSA.RAModelBridge.Correct root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (h : RaceLadder.Runs b (program root) c.pool τ u es v) (done : τ.Done x) :
    ∃ out heap, SSA.RAModelBridge.out root c = some out ∧ agrees v heap ∧
      some (SSA.Nom.Res.mk ∅ (x, heap)) ∈ out := by
  obtain ⟨d, exit, _, heap, _⟩ := exit_post correct init eq h done
  rw [SSA.RAModelBridge.out, ite_eq_right correct.safe]
  exact ⟨_, _, rfl, heap, .inl ⟨_, x, d, exit, rfl⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Proofs
