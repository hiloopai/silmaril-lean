module

public import Silmaril.Process.Mt.MaurerSqlite.Defs
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Protocol
import Silmaril.Process.Mt.MaurerPGA.Thms
import Silmaril.Process.Mt.Csl.Proc.Thms

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.MaurerSqlite

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.MaurerPGA Silmaril.Process.Mt.MaurerSqlite
open Silmaril.Process.Mt.Csl.Proc

variable {p : Layout} {locks : Mutexes} {m₀ : Memory} {C C' : Config}

theorem read_lifecycle {m : Memory} {tag : Byte}
    (perm : m.Permitted .read (p.address lifecycle.start) 1)
    (tagged : p.bytes m lifecycle.start = some tag) :
    m.readBytes (p.address lifecycle.start) 1 = some [tag] := by
  apply Memory.readWith_eq m .read _ [tag] perm
  intro i hi
  have z : i = 0 := by simpa using hi
  subst i
  simpa [Placement.bytes] using tagged

theorem checked_tag (tag : Byte) : checked [tag] = if tag = 1#8 then .body else .leave := by
  unfold checked
  simp only [decLE, Nat.mul_zero, Nat.add_zero, beq_iff_eq]
  have h : BitVec.ofNat 64 tag.toNat = 1#64 ↔ tag = 1#8 := by
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      have bound := tag.isLt
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag.toNat < 2 ^ 64 by omega)] at this
      exact BitVec.eq_of_toNat_eq this
    · rintro rfl
      rfl
  change (if BitVec.ofNat 64 tag.toNat = 1#64 then Phase.body else Phase.leave) = _
  by_cases ht : tag = 1#8
  · exact (ite_eq_left (h.mpr ht)).trans (ite_eq_left ht).symm
  · exact (ite_eq_right (fun e => ht (h.mp e))).trans (ite_eq_right ht).symm

theorem guard_read {m : Memory} (hm : InitialMemory p m) :
    ∃ tag, p.bytes m lifecycle.start = some tag ∧
      m.readBytes (p.address lifecycle.start) 1 = some [tag] := by
  obtain ⟨⟨tag, _, e, _, _⟩, perm⟩ := hm
  exact ⟨tag, e, read_lifecycle perm e⟩

private theorem init_shape {n : Nat} {t : Nat} {r : TRec ThreadState}
    (h : (initial p locks n m₀).th t = some r) :
    r = ⟨.run (atPhase p locks .enter (fun _ => 0)), none⟩ := by
  change (if t < n then some _ else none) = some r at h
  split at h <;> simp_all

theorem protocol_initial (n : Nat) (hm : InitialMemory p m₀) :
    ProtocolInvariant p locks m₀ (initial p locks n m₀) := by
  refine ⟨fun t r h => ⟨.enter, fun _ => 0, init_shape h⟩, ?_, ?_, rfl, hm,
    Memory.WritesWithin.refl _ _, ?_⟩
  · rintro t phase ⟨regs, e⟩
    have eq := phase_unique (TSt.run.inj (congrArg TRec.st (init_shape e)))
    subst phase
    simp [Phase.inside, owner, initial]
  · intro t d h
    cases h
  · rintro t ⟨regs, e⟩
    have eq := phase_unique (TSt.run.inj (congrArg TRec.st (init_shape e)))
    cases eq

private theorem phase_advance {t u : Nat} {phase q : Phase} {regs : Registers}
    (h : InPhase p locks (advance p locks C t phase regs) u q) :
    (u = t ∧ q = phase) ∨ (u ≠ t ∧ InPhase p locks C u q) := by
  by_cases e : u = t
  · subst u
    obtain ⟨s, hs⟩ := h
    have here : (advance p locks C t phase regs).th t = some (recordAt p locks (phase, regs)) := by
      simp [advance, setTh, upd, recordAt]
    rw [here] at hs
    have e := congrArg TRec.st (Option.some.inj hs)
    exact Or.inl ⟨rfl, (phase_unique (TSt.run.inj e)).symm⟩
  · exact Or.inr ⟨e, by simpa [InPhase, advance, setTh, upd, e] using h⟩

private theorem advance_shape (hi : ProtocolInvariant p locks m₀ C)
    (t : Nat) (phase : Phase) (regs : Registers) :
    ∀ u r, (advance p locks C t phase regs).th u = some r →
      ∃ q s, r = ⟨.run (atPhase p locks q s), none⟩ := by
  intro u r hr
  by_cases e : u = t
  · subst u
    simp [advance, setTh, upd] at hr
    exact ⟨phase, regs, hr.symm⟩
  · exact hi.shape u r (by simpa [advance, setTh, upd, e] using hr)

private theorem advance_here (t : Nat) (phase : Phase) (regs : Registers) :
    InPhase p locks (advance p locks C t phase regs) t phase :=
  ⟨regs, by simp [advance, setTh, upd]⟩

private theorem advance_else {t u : Nat} {phase : Phase} {regs : Registers}
    (ne : u ≠ t) (h : InCriticalSection p locks C u) :
    InCriticalSection p locks (advance p locks C t phase regs) u := by
  obtain ⟨q, inside, r, hr⟩ := h
  exact ⟨q, inside, r, by simpa [advance, setTh, upd, ne] using hr⟩

private theorem advance_occupant (hi : ProtocolInvariant p locks m₀ C)
    {t u d : Nat} {phase : Phase} {regs : Registers} (inside : phase.inside)
    (held : owner locks C = some (u, d)) :
    InCriticalSection p locks (advance p locks C t phase regs) u := by
  by_cases eq : u = t
  · subst u
    exact ⟨phase, inside, advance_here _ _ _⟩
  · exact advance_else eq (hi.occupant u d held)

theorem protocol_step (hi : ProtocolInvariant p locks m₀ C) (h : ProtocolStep p locks C C') :
    ProtocolInvariant p locks m₀ C' := by
  cases h
  case enter t regs current free =>
    refine ⟨advance_shape hi t .guard regs, ?_, ?_, hi.live, hi.db, hi.frame, ?_⟩
    · intro u q hq
      rcases phase_advance hq with ⟨rfl, rfl⟩ | ⟨ne, earlier⟩
      · simp [Phase.inside, owner, upd]
      · have held := hi.held u q earlier
        rw [free] at held
        simpa [owner, upd, ne.symm] using held
    · intro u d ho
      have e : some (t, 1) = some (u, d) := by simpa [owner, upd] using ho
      have et : t = u := congrArg Prod.fst (Option.some.inj e)
      subst u
      exact ⟨.guard, trivial, advance_here _ _ _⟩
    · intro u hq
      rcases phase_advance hq with ⟨_, he⟩ | ⟨_, earlier⟩
      · cases he
      · exact hi.openBody u earlier
  case guard t regs bs current read =>
    have old := (hi.held t .guard ⟨regs, current⟩).mp trivial
    obtain ⟨tag, e, rd⟩ := guard_read hi.db
    rw [read] at rd
    cases rd
    refine ⟨advance_shape hi t _ _, ?_, ?_, hi.live, hi.db, hi.frame, ?_⟩
    · intro u q hq
      rcases phase_advance hq with ⟨rfl, rfl⟩ | ⟨_, earlier⟩
      · rw [checked_tag]
        split <;> exact ⟨fun _ => old, fun _ => trivial⟩
      · exact hi.held u q earlier
    · intro u d h
      apply advance_occupant hi _ h
      rw [checked_tag]
      split <;> trivial
    · intro u hq
      rcases phase_advance hq with ⟨_, he⟩ | ⟨_, earlier⟩
      · rw [checked_tag] at he
        split at he
        · rename_i tagOpen
          simpa [DbOpen, advance, tagOpen] using e
        · cases he
      · exact hi.openBody u earlier
  case body t regs m' reply current cut =>
    obtain ⟨_, op, safe, writes⟩ := body_properties cut
    refine ⟨advance_shape hi t .leave regs, ?_, fun _ _ h => advance_occupant hi trivial h,
      hi.live, ⟨safe, (writes.permitted_iff ..).mpr hi.db.2⟩,
      hi.frame.trans writes, fun _ _ => op⟩
    intro u q hq
    rcases phase_advance hq with ⟨rfl, rfl⟩ | ⟨_, earlier⟩
    · exact hi.held _ .body ⟨regs, current⟩
    · exact hi.held u q earlier
  case leave t regs current held =>
    refine ⟨advance_shape hi t .idle regs, ?_, ?_, hi.live, hi.db, hi.frame, ?_⟩
    · intro u q hq
      rcases phase_advance hq with ⟨rfl, rfl⟩ | ⟨ne, earlier⟩
      · simp [Phase.inside, owner, upd]
      · have old := hi.held u q earlier
        rw [held] at old
        simp [owner, upd, ne.symm] at old ⊢
        exact old
    · intro u d ho
      simp [owner, upd] at ho
    · intro u hq
      rcases phase_advance hq with ⟨_, he⟩ | ⟨_, earlier⟩
      · cases he
      · exact hi.openBody u earlier
  case idle => exact hi

theorem protocol_reachable {n : Nat} (hm : InitialMemory p m₀)
    (run : MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C) :
    ProtocolInvariant p locks m₀ C := by
  induction run with
  | refl => exact protocol_initial n hm
  | tail _ hs ih => exact protocol_step ih (phase_sc_step ih.shape hs)

theorem protocol_safety (hi : ProtocolInvariant p locks m₀ C) : Safety p locks m₀ C := by
  refine ⟨hi.db.1, hi.frame, hi.openBody, ?_⟩
  rintro t u ⟨a, ha, atA⟩ ⟨b, hb, atB⟩
  have ea := (hi.held t a atA).mp ha
  have eb := (hi.held u b atB).mp hb
  exact congrArg Prod.fst (Option.some.inj (ea.symm.trans eb))

end Silmaril.Proofs.Process.Mt.MaurerSqlite
