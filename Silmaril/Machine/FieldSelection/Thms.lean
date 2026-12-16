module

public import Silmaril.Machine.FieldSelection.Defs
public import Silmaril.SSA.ControlFlow.Thms
import Silmaril.Proofs.Machine.FieldSelection.Core

public section
namespace Silmaril.Machine.FieldSelection
open SSA.Selection

/-- The complete span guard suffices for the folded DI address. -/
theorem loadSI_eq (m : Memory) (p : Ptr) (off : Nat) : loadSI m p off = field m p off :=
  Proofs.Machine.FieldSelection.loadSI_eq m p off

theorem diamond_run {A B : Type} (p : Ptr) (arm : Bool → Option A) (merge : Bool → A → B)
    (fuel : Nat) :
    (diamond p arm merge).run fuel .entry =
      if 3 ≤ fuel then (arm (decide (p = 0))).map (merge (decide (p = 0))) else none :=
  Proofs.Machine.FieldSelection.diamond_run p arm merge fuel

/-- Exact success criterion in terms of the input bytes. -/
theorem Getter.run_iff (g : Getter) (i : Input) (fuel : Nat) (o : Observation) :
    g.run i fuel = some o ↔ 3 ≤ fuel ∧ g.Produces i o :=
  Proofs.Machine.FieldSelection.run_iff g i fuel o

/-- The complete byte-span premise is also necessary for a live return. -/
theorem Getter.readable_iff (g : Getter) (i : Input) (n : Nat) :
    g.run i n ≠ none ↔ 3 ≤ n ∧ g.Readable i :=
  Proofs.Machine.FieldSelection.readable_iff g i n

/-- Replacing memory outside the accessed bytes preserves even failure. -/
theorem Getter.frame (g : Getter) (i : Input) (m : Memory) (fuel : Nat)
    (h : i.di g.base ≠ 0 → ∀ j < 4,
      m.readByte? ((i.di g.base).toNat + g.offset + j) =
        i.mem.readByte? ((i.di g.base).toNat + g.offset + j)) :
    g.run { i with mem := m } fuel = g.run i fuel :=
  Proofs.Machine.FieldSelection.frame g i m fuel h

/-- Different pseudo-register numberings can designate the same input. -/
theorem Getter.run_congr {f g : Getter} {i k : Input} (n : Nat)
    (hp : i.di f.base = k.di g.base) (hm : i.mem = k.mem)
    (ho : f.offset = g.offset) (hv : f.fallback = g.fallback) :
    f.run i n = g.run k n := by
  simp only [Getter.run, diamond_run, Getter.arm, hp, hm, ho, hv]

theorem project_install (s : Regs) (tmp dst : Nat) (o : Observation) :
    (install s tmp dst o).project dst = o := by
  simp [install, Packet.put, Packet.project, write]

theorem install_frame (s : Regs) (tmp dst : Nat) (o : Observation)
    (r : Nat) (ht : r ≠ tmp) (hd : r ≠ dst) :
    (install s tmp dst o).si r = s r := by
  simp [install, Packet.put, write, ht, hd]

theorem recognize_sound {A B : Type} [DecidableEq B] (f : A → B) (candidate : Option A)
    {b : B} {a : A} (h : recognize f candidate b = some a) : f a = b := by
  simp [recognize, Option.filter_eq_some_iff] at h
  exact h.2

theorem decode_sound {A B : Type} [Lean.FromJson B] [Lean.ToJson B]
    {recover : B → Option A} {j : Lean.Json} {t : B} {r : A}
    (h : decode recover j = some (t, r)) : recover t = some r :=
  Proofs.Machine.FieldSelection.decode_sound h

end Silmaril.Machine.FieldSelection
