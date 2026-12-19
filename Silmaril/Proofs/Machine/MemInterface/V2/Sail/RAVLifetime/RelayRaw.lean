module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayDefs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayControl
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayData
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Clocks
import all Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Reflection

/-! Invert raw steps using the existing serial reflection in this topic.
Read agreement is a property of every partial reply path. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
open RAVLifetime.Proofs (Follows Serial reflect follows_prefix split_word)
open Silmaril.X86.MemoryModel.Tso (Byte Execution)
open _root_.SSA (Val)
open _root_.SSA.RAV
open SchedulerRA (value)
open LifetimeOwnership (Cell Event)
variable {c : Cell} {s z : Data} {g : History} {V : View} {b : Byte}
    {ps : List Job} {es : List Event} {σ τ : RAVLifetime.Pool (Val Nat)}

private theorem follows_tail (held : Holds g s 0 c.addr b) (nz : ∀ p ∈ ps, p.1 ≠ 0) :
    Follows s (suffix c (last b ps) ps) := by
  induction ps generalizing s b with
  | nil =>
    refine ⟨?_, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
    rintro v z ⟨_, ⟨_, phase, hit, sub, _⟩, _⟩
    obtain ⟨_, l, W, eq, _⟩ := held
    have entry := eq ▸ wr_val_self g c.addr l l.property (value b) W
    change @Eq (Val Nat) v (value b)
    exact (read_mem entry phase hit sub).2.2.1.trans (Hist.lastVal_one ..)
  | cons p ps ih =>
    refine ⟨trivial, fun _ spawn => ⟨trivial, fun _ write =>
      ⟨trivial, fun _ ack => ⟨trivial, fun u join => ?_⟩⟩⟩⟩
    obtain ⟨_, _, rfl⟩ := spawn
    cases ack
    subst u
    have hi := nz p (by simp)
    exact ih (holds_join (after_write (holds_spawn held hi) write) hi hi.symm)
      (fun q hq => nz q (List.mem_cons_of_mem _ hq))

private theorem follows (av : Available (initial V g) c ps) :
    Follows (initial V g) (relay c b (last b ps) ps) :=
  ⟨trivial, fun _ act => follows_tail (after_alloc (fresh_of_alloc act) act) (fun p hp => (av p hp).1)⟩

private theorem invert (steps : Execution Serial (target b (ps.map Prod.snd)) es σ)
    (ok : Follows (initial V g) es)
    (raw : Execution Step ((target b (ps.map Prod.snd), Views.init V), g) (binders es)
      ((τ, z.views), z.mem)) :
    τ = σ ∧ Runs (target b (ps.map Prod.snd)) (initial V g) es τ z := by
  obtain ⟨u, rep, out⟩ := reflect steps ok raw
  have code : τ = σ := congrArg (fun p => p.1.1) out
  have data : z = u := congrArg (fun p => Data.mk p.1.2 p.2) out
  subst τ
  subst z
  exact ⟨rfl, steps.map id (fun cmd => cmd.1), rep⟩

theorem recover_prefix (av : Available (initial V g) c ps) (pre : es <+: relay c b (last b ps) ps)
    (raw : Execution Step ((target b (ps.map Prod.snd), Views.init V), g)
      (binders es) ((τ, z.views), z.mem)) :
    Runs (target b (ps.map Prod.snd)) (initial V g) es τ z := by
  obtain ⟨ys, hy⟩ := pre
  obtain ⟨_, whole, _⟩ := Current.script av b (last b ps)
  rw [← hy] at whole
  obtain ⟨_, steps, _⟩ := split_word whole
  exact (invert steps (follows_prefix (ys := ys) (hy.symm ▸ follows av)) raw).2

theorem recover (av : Available (initial V g) c ps)
    (raw : Execution Step ((target b (ps.map Prod.snd), Views.init V), g)
      (binders (relay c b (last b ps) ps)) ((τ, z.views), z.mem)) :
    Runs (target b (ps.map Prod.snd)) (initial V g) (relay c b (last b ps) ps) τ z ∧
      τ.Done (value (last b ps)) := by
  obtain ⟨_, steps, done⟩ := Current.script av b (last b ps)
  obtain ⟨rfl, go⟩ := invert steps (follows av) raw
  exact ⟨go, done⟩

theorem raw_iff (ha : Fresh (initial V g) c.addr) (av : Available (initial V g) c ps) :
    (∃ τ, Execution Step ((target b (ps.map Prod.snd), Views.init V), g)
      (binders (relay c b (last b ps) ps)) ((τ, z.views), z.mem)) ↔
      ∃ w : Time, ps.length < w.val ∧ z = initial (V.set c.addr w) g := by
  constructor
  · rintro ⟨τ, run⟩
    exact ((relay_iff ps ha av).1 (recover av run).1.2).2
  · intro ts
    obtain ⟨τ, steps, _⟩ := Current.script av b (last b ps)
    exact ⟨τ, RAVLifetime.project ⟨steps.map id (fun cmd => cmd.1), (relay_iff ps ha av).2 ⟨rfl, ts⟩⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
