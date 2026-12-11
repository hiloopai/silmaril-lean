module

public import Silmaril.Process.Mt.MaurerPGA.Defs
import Silmaril.Proofs.Process.Mt.MaurerPGA.Placement

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.MaurerPGA

open Silmaril.Process Silmaril.Process.Mt Silmaril.Process.Mt.MaurerPGA
open Silmaril.Process.Mt.Csl Silmaril.Process.Mt.Csl.Proc
open Silmaril.Elgot.ITree (vis)
open Silmaril.X86.MemEvent (Event)

variable {H γ : Type} {size : H → Nat}

theorem local_effect {s : State size γ} {m m' : Memory} {es : List Event}
    {next : Bool → Thread size γ} {l : Local size} {s' : State size γ}
    {t : Nat} {g : γ} (hc : head s.cursor = .action (.local l) next)
    (hs : (isa size γ).step t s m g (.step s' (some es) m')) :
    (∀ w, accLocs (some es) (.byte w) ↔ ∃ a ∈ l.footprint, s.placement.address a = w) ∧
    m.WritesWithin m' (fun w => ∃ a ∈ l.footprint, s.placement.address a = w) := by
  simp only [isa, hc, actionStep] at hs
  cases l with
  | regs op test =>
    simp [Local.effect, Plain.run] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact ⟨fun _ => by simp [accLocs, Local.footprint], Memory.WritesWithin.refl _ _⟩
  | load dst a test =>
    cases h : m.readBytes (s.placement.address a.start) a.width <;>
      simp [Local.effect, Plain.run, h] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact ⟨fun w => by simpa [accLocs, Local.footprint] using
      (event_covers s.placement a .load w), Memory.WritesWithin.refl _ _⟩
  | store a v =>
    cases hw : m.writeBytes (s.placement.address a.start) (le a.width (v s.regs)) <;>
      simp [Local.effect, Plain.run, hw] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    have hlen : (le a.width (v s.regs)).length = a.width := by simp [le]
    refine ⟨fun w => by simpa [accLocs, Local.footprint] using
      (event_covers s.placement a .store w), ?_⟩
    refine ⟨(Memory.writeBytes_writesOnly hw).1, fun w outside => ?_⟩
    have hn : ¬ (a.event s.placement .store).Covers w := fun hit =>
      outside ((event_covers s.placement a .store w).mp hit)
    change ¬ (s.placement.address a.start ≤ w ∧ w < s.placement.address a.start + a.width) at hn
    exact (Memory.writeBytes_writesOnly hw).2 w (by omega)

private theorem readable_backing (bytes : ByteMemory) (base width : Nat)
    (backed : ∀ i < width, (bytes.get? (base + i)).isSome) :
    (Memory.readBacking bytes base width).isSome := by
  induction width generalizing base with
  | zero => rfl
  | succ width ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (backed 0 (by omega))
    change bytes.get? base = some b at hb
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (ih (base + 1) fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using backed (i + 1) (by omega))
    unfold Memory.readBacking
    rw [hb, hbs]
    rfl

theorem local_ready {p : Placement size} {G : Glob γ} {l : Local size}
    {h : ResourceHeap γ} (regs : Registers) (owns : Owns p h l.footprint)
    (ag : (store γ).Agrees h G) (perm : l.Permitted p G.mem) :
    ((l.effect regs).run p regs G.mem).isSome := by
  cases l with
  | regs => rfl
  | load dst a test =>
    have backed (i : Nat) (hi : i < a.width) :
        (G.mem.bytes.get? (p.address a.start + i)).isSome := by
      have e : p.address (a.cell ⟨i, hi⟩) = p.address a.start + i := by
        simp [Placement.address, Span.start, Span.cell, Nat.add_assoc]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (owns _ ⟨⟨i, hi⟩, rfl⟩)
      have hv' := ag _ _ hv
      change (G.mem.bytes.get? (p.address (a.cell ⟨i, hi⟩))).map Val.byte = some v at hv'
      rw [e] at hv'
      cases he : G.mem.bytes.get? (p.address a.start + i) with
      | none =>
        rw [he] at hv'
        cases hv'
      | some => rfl
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (readable_backing _ _ _ backed)
    have yes : G.mem.checkSpan .read (p.address a.start) a.width = true := perm
    simp [Local.effect, Plain.run, Memory.readBytes, Memory.readWith, yes, hbs]
  | store a value =>
    have yes : G.mem.checkSpan .write (p.address a.start) (le a.width (value regs)).length = true := by
      simpa [le] using (show G.mem.checkSpan .write (p.address a.start) a.width = true from perm)
    simp [Local.effect, Plain.run, Memory.writeBytes, yes]


theorem local_locOk {s : State size γ} {r : TRec (State size γ)} {l : Local size}
    {h : Heap Loc (Val γ)} {t : Nat} {next : Bool → Thread size γ}
    {P : PrimTable γ} {base : Base γ} {K : TRec (State size γ) → Heap Loc (Val γ) → Prop}
    (hr : r.st = .run s) (hc : head s.cursor = .action (.local l) next)
    (owns : Owns s.placement h l.footprint)
    (permitted : ∀ G, (store γ).Agrees h G → l.Permitted s.placement G.mem)
    (cont : ∀ G rs reply es m', (store γ).Agrees h G →
      (l.effect s.regs).run s.placement s.regs G.mem = some (rs, reply, es, m') →
      K { r with st := .run (s.resume next reply rs) } ((store γ).cut h { G with mem := m' })) :
    LocOk (procT (isa size γ) P base) K t r h := by
  intro G ag
  obtain ⟨⟨rs, reply, es, m'⟩, he⟩ := Option.isSome_iff_exists.mp (local_ready s.regs owns ag (permitted G ag))
  have sole (o) : (isa size γ).step t s G.mem G.g o ↔
      o = .step (s.resume next reply rs) (some es) m' := by
    simp [isa, hc, actionStep, he]
  have facts := local_effect hc ((sole _).mpr rfl)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, s₁, h₁, st⟩
    rw [hr] at h₁
    cases h₁
    cases (sole _).mp st
  · rintro loc ⟨s₁, s₂, es₁, m₁, h₁, st, fp⟩
    rw [hr] at h₁
    cases h₁
    cases (sole _).mp st
    cases loc with
    | byte w =>
      obtain ⟨a, ha, rfl⟩ := (facts.1 w).mp fp
      exact owns a ha
    | regions | lock | ghost | mode | status => cases fp
  · rintro r' G' ⟨_, st⟩
    cases st with
    | user h₁ st =>
      rw [hr] at h₁
      cases h₁
      cases (sole _).mp st
      refine ⟨?_, cont _ _ _ _ _ ag he⟩
      intro loc hout
      cases loc with
      | byte w =>
        have hframe := facts.2.2 w (by
          rintro ⟨a, ha, rfl⟩
          simpa [hout] using owns a ha)
        exact congrArg (Option.map Val.byte) hframe
      | regions => simp [store, facts.2.1]
      | lock | ghost | mode | status => rfl

end Silmaril.Proofs.Process.Mt.MaurerPGA
